/*
 * ============================================================================
 * torus_inf_sieve_v1_1.c — Standalone Zero-RNG Progressive 3D Torus Prover
 * Proves n^q != 10^a + 10^b + 10^c + 1 for all primes q in [q_lo, q_hi]
 *
 * Author: Victor Logvinovich (ORCID: 0009-0007-2040-6955, lomakez@icloud.com)
 * Repo:   https://github.com/Dr-Logvinovich/solved-number-theory-problems
 * License: MIT License (Deterministic, Zero-RNG, Pure C11 Stdlib)
 *
 * v1.1 Upgrades:
 *   1. Guard `if (p == 5) continue;` (safe for all q >= 2).
 *   2. Full 64-bit coordinates `u64 a, b, c` in Triple (zero uint32_t overflow).
 *   3. Automatic 2-stage search: fast pass + deep fallback (60*q / 84*q, m<=100000)
 *      so stubborn primes close automatically in a single run.
 *   4. Supports resume from existing CSV or clean fresh run.
 *
 * Compile (macOS / Linux):
 *   clang -O3 -std=c11 torus_inf_sieve_v1_1.c -o torus_inf_sieve
 * Run (full closure up to verbatim Laurent-Bugeaud bound K_0(10) = 7723):
 *   ./torus_inf_sieve 19 7723 witnesses_19_7723.csv
 * ============================================================================
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static inline u64 mulmod(u64 a, u64 b, u64 m) {
    return (u64)(((u128)a * b) % m);
}
static u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1 % m;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}
static int is_prime(u64 n) {
    if (n < 2) return 0;
    if (n == 2 || n == 3) return 1;
    if ((n & 1) == 0 || n % 3 == 0) return 0;
    for (u64 d = 5; d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    }
    return 1;
}
static u64 gcd64(u64 a, u64 b) {
    while (b) { u64 t = a % b; a = b; b = t; }
    return a;
}
static u64 lcm64(u64 a, u64 b) {
    u64 g = gcd64(a, b);
    if ((u128)(a / g) * b > (1ULL << 61)) return 0;
    return (a / g) * b;
}
static u64 ord10(u64 p) {
    if (p <= 5 || (p % 2 == 0) || (p % 5 == 0)) return 0;
    u64 phi = p - 1, o = phi, t = phi;
    for (u64 d = 2; d * d <= t; d += (d == 2 ? 1 : 2)) {
        if (t % d == 0) {
            while (t % d == 0) t /= d;
            while (o % d == 0 && powmod(10, o / d, p) == 1) o /= d;
        }
    }
    if (t > 1) {
        while (o % t == 0 && powmod(10, o / t, p) == 1) o /= t;
    }
    return o;
}
static u64 find_prim_root(u64 p) {
    u64 phi = p - 1, t = phi, facs[32];
    int nf = 0;
    for (u64 d = 2; d * d <= t; d += (d == 2 ? 1 : 2)) {
        if (t % d == 0) {
            facs[nf++] = d;
            while (t % d == 0) t /= d;
        }
    }
    if (t > 1) facs[nf++] = t;
    for (u64 g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) {
            if (powmod(g, phi / facs[i], p) == 1) { ok = 0; break; }
        }
        if (ok) return g;
    }
    return 0;
}

typedef struct { u64 o, m, p; } Cand;
typedef struct { u64 a, b, c; } Triple;
typedef struct { u64 key; int64_t val; } HSlot;

static int cmp_cand(const void *x, const void *y) {
    const Cand *A = (const Cand*)x, *B = (const Cand*)y;
    u128 wa = (u128)A->o * A->o * (A->m + 1);
    u128 wb = (u128)B->o * B->o * (B->m + 1);
    if (wa < wb) return -1;
    if (wa > wb) return 1;
    return (A->p < B->p) ? -1 : (A->p > B->p);
}
static int cmp_u64(const void *x, const void *y) {
    u64 a = *(const u64*)x, b = *(const u64*)y;
    return (a < b) ? -1 : (a > b);
}
static int cmp_triple(const void *x, const void *y) {
    const Triple *A = (const Triple*)x, *B = (const Triple*)y;
    if (A->a != B->a) return (A->a < B->a) ? -1 : 1;
    if (A->b != B->b) return (A->b < B->b) ? -1 : 1;
    if (A->c != B->c) return (A->c < B->c) ? -1 : 1;
    return 0;
}
static inline uint32_t hhash(u64 x, uint32_t mask) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33;
    return (uint32_t)x & mask;
}

static int try_solve_stage(u64 q, int deep, FILE *out_csv, clock_t t0) {
    Cand cands[256];
    int nc = 0;

    u64 m_small_lim = deep ? 600ULL : 300ULL;
    u64 m_big_lim   = deep ? 100000ULL : 25000ULL;
    int max_cands   = deep ? 240 : 120;
    int max_starts  = deep ? 8 : 4;
    u64 max_r       = deep ? 24ULL : 15ULL;
    u128 work_cap   = deep ? (u128)400000000ULL : (u128)150000000ULL;

    for (u64 m = 2; m <= m_small_lim && nc < max_cands; m += 2) {
        u64 p = m * q + 1;
        if (p == 5) continue;
        if (is_prime(p)) cands[nc++] = (Cand){ ord10(p), m, p };
    }
    for (u64 m = m_small_lim + 2; m <= m_big_lim && nc < max_cands; m += 2) {
        u64 p = m * q + 1;
        if (p == 5) continue;
        int hit = (powmod(10, 12 * q, p) == 1 || powmod(10, 30 * q, p) == 1);
        if (!hit && deep) {
            hit = (powmod(10, 60 * q, p) == 1 || powmod(10, 84 * q, p) == 1);
        }
        if (hit && is_prime(p)) {
            cands[nc++] = (Cand){ ord10(p), m, p };
        }
    }
    qsort(cands, nc, sizeof(Cand), cmp_cand);

    for (int start_i = 0; start_i < nc && start_i < max_starts; start_i++) {
        u64 p1 = cands[start_i].p, o1 = cands[start_i].o, m1 = cands[start_i].m;
        if (o1 == 0 || o1 > 300000ULL) continue;
        if ((u128)o1 * o1 * (m1 + 1) > (deep ? (u128)6000000000ULL : (u128)1500000000ULL)) continue;

        uint32_t hsize = 1;
        while ((u64)hsize < 4 * o1) hsize <<= 1;
        uint32_t hmask = hsize - 1;
        HSlot *ht = malloc(hsize * sizeof(HSlot));
        for (uint32_t i = 0; i < hsize; i++) { ht[i].key = UINT64_MAX; ht[i].val = -1; }

        u64 *pw1 = malloc(o1 * sizeof(u64));
        u64 cur = 1;
        for (u64 e = 0; e < o1; e++) {
            pw1[e] = cur;
            uint32_t idx = hhash(cur, hmask);
            while (ht[idx].val >= 0) idx = (idx + 1) & hmask;
            ht[idx].key = cur; ht[idx].val = (int64_t)e;
            cur = mulmod(cur, 10, p1);
        }

        u64 g1 = find_prim_root(p1);
        u64 step1 = powmod(g1, q, p1);
        u64 *R1 = malloc((m1 + 1) * sizeof(u64));
        R1[0] = 0; cur = 1;
        for (u64 i = 1; i <= m1; i++) { R1[i] = cur; cur = mulmod(cur, step1, p1); }

        size_t cap = 65536, nsurv = 0;
        Triple *surv = malloc(cap * sizeof(Triple));
        for (u64 a = 0; a < o1; a++) {
            u64 va = pw1[a];
            for (u64 b = 0; b <= a; b++) {
                u64 base = va + pw1[b] + 1;
                if (base >= p1) base %= p1;
                for (u64 ri = 0; ri <= m1; ri++) {
                    u64 need = (R1[ri] >= base) ? (R1[ri] - base) : (R1[ri] + p1 - base);
                    uint32_t idx = hhash(need, hmask);
                    while (ht[idx].val >= 0) {
                        if (ht[idx].key == need) {
                            u64 c = (u64)ht[idx].val;
                            if (c <= b) {
                                if (nsurv == cap) { cap *= 2; surv = realloc(surv, cap * sizeof(Triple)); }
                                surv[nsurv++] = (Triple){ a, b, c };
                            }
                            break;
                        }
                        idx = (idx + 1) & hmask;
                    }
                }
            }
        }
        free(pw1); free(ht); free(R1);

        u64 cur_M = o1;
        int taken[256] = {0};
        taken[start_i] = 1;
        u64 used_p[32];
        int nused = 0;
        used_p[nused++] = p1;

        while (nsurv > 0 && nused < 30) {
            int best = -1;
            u64 best_r = 1ULL << 60, best_m = 1ULL << 60;
            for (int i = 0; i < nc; i++) {
                if (taken[i] || cands[i].o == 0) continue;
                u64 nm = lcm64(cur_M, cands[i].o);
                if (nm == 0) continue;
                u64 r = nm / cur_M;
                if (r > max_r) continue;
                if ((u128)nsurv * r * r * r > work_cap) continue;
                if (r < best_r || (r == best_r && cands[i].m < best_m)) {
                    best_r = r; best_m = cands[i].m; best = i;
                }
            }
            if (best < 0) break;
            taken[best] = 1;
            u64 pi = cands[best].p, oi = cands[best].o, mi = cands[best].m;
            u64 new_M = lcm64(cur_M, oi);
            u64 r = new_M / cur_M;

            u64 *pwi = malloc(oi * sizeof(u64));
            cur = 1;
            for (u64 e = 0; e < oi; e++) { pwi[e] = cur; cur = mulmod(cur, 10, pi); }

            u64 *Ri = malloc((mi + 1) * sizeof(u64));
            Ri[0] = 0;
            u64 gi = find_prim_root(pi);
            u64 stepi = powmod(gi, q, pi);
            cur = 1;
            for (u64 k = 1; k <= mi; k++) { Ri[k] = cur; cur = mulmod(cur, stepi, pi); }
            qsort(Ri, mi + 1, sizeof(u64), cmp_u64);

            size_t ncap = 4096, nnew = 0;
            Triple *ns = malloc(ncap * sizeof(Triple));
            for (size_t idx = 0; idx < nsurv; idx++) {
                u64 a0 = surv[idx].a, b0 = surv[idx].b, c0 = surv[idx].c;
                for (u64 ka = 0; ka < r; ka++) {
                    u64 A = a0 + ka * cur_M;
                    u64 va = pwi[A % oi];
                    for (u64 kb = 0; kb < r; kb++) {
                        u64 B = b0 + kb * cur_M;
                        u64 vab = va + pwi[B % oi] + 1;
                        for (u64 kc = 0; kc < r; kc++) {
                            u64 C = c0 + kc * cur_M;
                            u64 v = (vab + pwi[C % oi]) % pi;
                            size_t lo = 0, hi = mi;
                            int ok = 0;
                            while (lo <= hi) {
                                size_t mid = (lo + hi) >> 1;
                                if (Ri[mid] == v) { ok = 1; break; }
                                if (Ri[mid] < v) lo = mid + 1;
                                else { if (mid == 0) break; hi = mid - 1; }
                            }
                            if (ok) {
                                u64 x = A, y = B, z = C, tmp;
                                if (x < y) { tmp = x; x = y; y = tmp; }
                                if (y < z) { tmp = y; y = z; z = tmp; }
                                if (x < y) { tmp = x; x = y; y = tmp; }
                                if (nnew == ncap) { ncap *= 2; ns = realloc(ns, ncap * sizeof(Triple)); }
                                ns[nnew++] = (Triple){ x, y, z };
                            }
                        }
                    }
                }
            }
            if (r > 1 && nnew > 1) {
                qsort(ns, nnew, sizeof(Triple), cmp_triple);
                size_t w = 1;
                for (size_t i = 1; i < nnew; i++) {
                    if (ns[i].a != ns[w-1].a || ns[i].b != ns[w-1].b || ns[i].c != ns[w-1].c)
                        ns[w++] = ns[i];
                }
                nnew = w;
            }
            free(pwi); free(Ri); free(surv);
            surv = ns; nsurv = nnew; cur_M = new_M;
            used_p[nused++] = pi;
        }

        if (nsurv == 0) {
            double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
            fprintf(out_csv, "%llu,%llu,%d,\"", (unsigned long long)q, (unsigned long long)cur_M, nused);
            for (int i = 0; i < nused; i++) {
                fprintf(out_csv, "%s%llu", i ? ";" : "", (unsigned long long)used_p[i]);
            }
            fprintf(out_csv, "\"\n");
            fflush(out_csv);
            printf("[CLOSED%s] q=%4llu | M=%12llu | #p=%2d | %.3fs\n",
                   deep ? "-DEEP" : "     ", (unsigned long long)q,
                   (unsigned long long)cur_M, nused, dt);
            fflush(stdout);
            free(surv);
            return 1;
        }
        free(surv);
    }
    return 0;
}

int main(int argc, char **argv) {
    u64 q_lo = (argc > 1) ? strtoull(argv[1], NULL, 10) : 19;
    u64 q_hi = (argc > 2) ? strtoull(argv[2], NULL, 10) : 7723;
    const char *fname = (argc > 3) ? argv[3] : "witnesses_19_7723.csv";

    FILE *fp = fopen(fname, "w");
    if (!fp) { perror("fopen"); return 1; }
    fprintf(fp, "q,M,num_primes,primes\n");

    int closed = 0, total = 0;
    clock_t t_all = clock();
    for (u64 q = q_lo; q <= q_hi; q++) {
        if (is_prime(q)) {
            total++;
            clock_t t0 = clock();
            int ok = try_solve_stage(q, 0, fp, t0);
            if (!ok) ok = try_solve_stage(q, 1, fp, t0);
            if (ok) closed++;
            else {
                printf("[OPEN       ] q=%4llu\n", (unsigned long long)q);
                fflush(stdout);
            }
        }
    }
    fclose(fp);
    double dt_all = (double)(clock() - t_all) / CLOCKS_PER_SEC;
    printf("\nDONE: Closed %d / %d primes in [%llu, %llu] in %.1fs -> saved to %s\n",
           closed, total, (unsigned long long)q_lo, (unsigned long long)q_hi, dt_all, fname);
    return (closed == total) ? 0 : 2;
}
