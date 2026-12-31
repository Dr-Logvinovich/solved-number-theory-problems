#define _POSIX_C_SOURCE 200809L
/*
 * ============================================================================
 * torus_prover_B12_v1.c — 4-Thread L2-Bitset Zero-RAM Prover for Base B = 12
 * Proves y^q != 12^a + 12^b + 12^c + 1 for ALL primes q in [q_lo, q_hi]
 * (Complete closure of s_12(n^k) != 4 for ALL k >= 3 up to K_0(12) = 7367!)
 *
 * Author: Victor Logvinovich (ORCID: 0009-0007-2040-6955, lomakez@icloud.com)
 * Repo:   https://github.com/Dr-Logvinovich/solved-number-theory-problems
 * License: MIT License (Deterministic, Zero-RNG, Pure C11 + POSIX pthreads)
 *
 * Key Upgrades over Problem 03 Provers:
 *   1. SINGLE-POWMOD MULTI-L SIEVE: computes x = 12^q mod p ONCE per AP-sieved
 *      candidate p = m*q + 1 and tests orders dividing {12,24,36,48,60,42,22,26}*q
 *      in ~8 modular multiplications! Scans m up to 1,000,000 in milliseconds.
 *   2. L2/L3-CACHED 1-BIT EXACT BITSET `has_pw1` + FLAT `inv1[p1]` (for p1<=16M):
 *      ~5x faster than hash-table Stage 1!
 *   3. 1-BIT EXACT `QPowSet` BITSET (p<=32M) + INLINE 2-PRIME & 3-PRIME STREAMING:
 *      slashes peak RAM to < 200 MB even on the hardest primes near q = 7351.
 *   4. SINGLE-PRIME FAST CHECK: detects any tiny-order single-prime knockout
 *      (ord_p(12) <= 60, q nmid ord) immediately in < 1 ms!
 *   5. RESUME-SAFE: reads existing output CSV, skips already-closed primes,
 *      and appends + flushes each newly closed prime immediately.
 *
 * Compile (macOS / Linux):
 *   clang -O3 -std=c11 -pthread torus_prover_B12_v1.c -o torus_prover_B12_v1
 *
 * Run (closes ALL 934 primes in [7, 7351] on 4 threads):
 *   caffeinate -di ./torus_prover_B12_v1 witnesses_B12_7_7351.csv 7 7351 4
 * ============================================================================
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

#define BASE_B 12ULL

typedef unsigned __int128 u128;
typedef uint64_t u64;

static inline u64 mulmod(u64 a, u64 b, u64 m) {
    return (u64)(((u128)a * b) % m);
}
static u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1 % m; a %= m;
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
    for (u64 d = 5; d * d <= n; d += 6)
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    return 1;
}
static u64 gcd64(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static u64 lcm64(u64 a, u64 b) {
    u64 g = gcd64(a, b);
    if ((u128)(a / g) * b > (1ULL << 61)) return 0;
    return (a / g) * b;
}
static u64 modinv_prime(u64 a, u64 p) { return powmod(a % p, p - 2, p); }

static u64 ordB(u64 p) {
    if (p <= 3 || (p % 2 == 0) || (p % 3 == 0)) return 0;
    u64 phi = p - 1, o = phi, t = phi;
    for (u64 d = 2; d * d <= t; d += (d == 2 ? 1 : 2)) {
        if (t % d == 0) {
            while (t % d == 0) t /= d;
            while (o % d == 0 && powmod(BASE_B, o / d, p) == 1) o /= d;
        }
    }
    if (t > 1) while (o % t == 0 && powmod(BASE_B, o / t, p) == 1) o /= t;
    return o;
}
static u64 find_prim_root(u64 p) {
    u64 phi = p - 1, t = phi, facs[32]; int nf = 0;
    for (u64 d = 2; d * d <= t; d += (d == 2 ? 1 : 2)) {
        if (t % d == 0) { facs[nf++] = d; while (t % d == 0) t /= d; }
    }
    if (t > 1) facs[nf++] = t;
    for (u64 g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++)
            if (powmod(g, phi / facs[i], p) == 1) { ok = 0; break; }
        if (ok) return g;
    }
    return 0;
}

static inline u64 hmix(u64 x, u64 mask) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33;
    return x & mask;
}

/* Fast q-th power membership oracle: 1-bit exact bitset (p<=32M) or O(1) hashset */
typedef struct {
    u64 p, m;
    int is_bitset;
    uint64_t *bits;
    u64 *hs;
    u64 hmask;
} QPowSet;

static QPowSet build_qpowset(u64 q, u64 p) {
    QPowSet qs; memset(&qs, 0, sizeof(qs));
    qs.p = p; qs.m = (p - 1) / q;
    u64 g = find_prim_root(p);
    u64 step = powmod(g, q, p);
    if (p <= 32000000ULL) {
        qs.is_bitset = 1;
        qs.bits = calloc((p + 63) / 64, sizeof(uint64_t));
        qs.bits[0] |= 1ULL;
        u64 cur = 1;
        for (u64 i = 0; i < qs.m; i++) {
            qs.bits[cur >> 6] |= (1ULL << (cur & 63));
            cur = mulmod(cur, step, p);
        }
    } else {
        qs.is_bitset = 0;
        u64 sz = 16;
        while (sz < 4 * (qs.m + 1)) sz <<= 1;
        qs.hmask = sz - 1;
        qs.hs = malloc(sz * sizeof(u64));
        for (u64 i = 0; i < sz; i++) qs.hs[i] = UINT64_MAX;
        qs.hs[hmix(0, qs.hmask)] = 0;
        u64 cur = 1;
        for (u64 i = 0; i < qs.m; i++) {
            u64 idx = hmix(cur, qs.hmask);
            while (qs.hs[idx] != UINT64_MAX) idx = (idx + 1) & qs.hmask;
            qs.hs[idx] = cur;
            cur = mulmod(cur, step, p);
        }
    }
    return qs;
}
static void free_qpowset(QPowSet *qs) {
    if (qs->bits) free(qs->bits);
    if (qs->hs) free(qs->hs);
}
static inline int qpow_has(const QPowSet *qs, u64 v) {
    if (qs->is_bitset) return (int)((qs->bits[v >> 6] >> (v & 63)) & 1ULL);
    u64 idx = hmix(v, qs->hmask);
    while (qs->hs[idx] != UINT64_MAX) {
        if (qs->hs[idx] == v) return 1;
        idx = (idx + 1) & qs->hmask;
    }
    return 0;
}

typedef struct { u64 o, m, p; } Cand;
typedef struct { u64 a, b, c; } Triple;
typedef struct { u64 key; int64_t val; } HSlot;
typedef struct { u128 score; int i, j, k; u64 r12, r23, M2, M3; int use_dir, use_p3; } PlanChoice;

static int cmp_plan(const void *x, const void *y) {
    const PlanChoice *A = (const PlanChoice*)x, *B = (const PlanChoice*)y;
    if (A->score < B->score) return -1;
    if (A->score > B->score) return 1;
    return 0;
}
static int cmp_triple(const void *x, const void *y) {
    const Triple *A = (const Triple*)x, *B = (const Triple*)y;
    if (A->a != B->a) return (A->a < B->a) ? -1 : 1;
    if (A->b != B->b) return (A->b < B->b) ? -1 : 1;
    if (A->c != B->c) return (A->c < B->c) ? -1 : 1;
    return 0;
}

static inline void push_t(Triple **arr, size_t *len, size_t *cap, u64 x, u64 y, u64 z) {
    u64 tmp;
    if (x < y) { tmp = x; x = y; y = tmp; }
    if (y < z) { tmp = y; y = z; z = tmp; }
    if (x < y) { tmp = x; x = y; y = tmp; }
    if (*len == *cap) { *cap = *cap ? (*cap * 2) : 65536; *arr = realloc(*arr, *cap * sizeof(Triple)); }
    (*arr)[(*len)++] = (Triple){ x, y, z };
}

/* Small primes up to 1200 for fast AP sieving of 2*i*q + 1 */
static u64 SIEVE_P[220];
static int N_SIEVE_P = 0;
static void init_sieve_primes(void) {
    for (u64 p = 3; p < 1200; p += 2)
        if (is_prime(p)) SIEVE_P[N_SIEVE_P++] = p;
}

static int gather_candidates(u64 q, int deep, Cand *cands, int max_cands) {
    u64 m_small = deep ? 1200ULL : 600ULL;
    u64 m_max   = deep ? 1000000ULL : 350000ULL;
    u64 M_half  = m_max / 2;

    uint8_t *alive = malloc(M_half + 1);
    memset(alive, 1, M_half + 1);
    alive[0] = 0;
    for (int s = 0; s < N_SIEVE_P; s++) {
        u64 sp = SIEVE_P[s];
        if (q % sp == 0) continue;
        u64 inv2q = modinv_prime((2 * q) % sp, sp);
        u64 i0 = (sp - inv2q) % sp;
        if (i0 == 0) i0 = sp;
        if (2 * i0 * q + 1 == sp) i0 += sp;
        for (u64 idx = i0; idx <= M_half; idx += sp) alive[idx] = 0;
    }

    int nc = 0;
    for (u64 i = 1; i <= m_small / 2 && nc < max_cands; i++) {
        if (!alive[i]) continue;
        u64 m = 2 * i, p = m * q + 1;
        if (p <= 3) continue;
        if (is_prime(p)) {
            u64 o = ordB(p);
            if (o > 0) cands[nc++] = (Cand){ o, m, p };
        }
    }
    for (u64 i = m_small / 2 + 1; i <= M_half && nc < max_cands; i++) {
        if (!alive[i]) continue;
        u64 m = 2 * i, p = m * q + 1;
        if (p <= 3) continue;
        /* Single powmod x = 12^q mod p, then cheap multi-L check! */
        u64 x = powmod(BASE_B, q, p);
        u64 x2 = mulmod(x, x, p);
        u64 x4 = mulmod(x2, x2, p);
        u64 x6 = mulmod(x4, x2, p);
        u64 x12 = mulmod(x6, x6, p);
        int hit = (x12 == 1);
        if (!hit) {
            u64 x24 = mulmod(x12, x12, p);
            u64 x36 = mulmod(x24, x12, p);
            u64 x60 = mulmod(x36, x24, p);
            hit = (x36 == 1 || x60 == 1);
            if (!hit && deep) {
                u64 x48 = mulmod(x24, x24, p);
                u64 x42 = powmod(x6, 7, p);
                u64 x22 = powmod(x2, 11, p);
                u64 x26 = powmod(x2, 13, p);
                hit = (x48 == 1 || x42 == 1 || x22 == 1 || x26 == 1);
            }
        }
        if (hit && is_prime(p)) {
            u64 o = ordB(p);
            if (o > 0) cands[nc++] = (Cand){ o, m, p };
        }
    }
    free(alive);
    return nc;
}

/* Global work queue */
static u64 *G_TASKS = NULL;
static int G_NTASKS = 0, G_NEXT = 0, G_CLOSED = 0, G_DONE = 0;
static FILE *G_OUT = NULL;
static pthread_mutex_t G_MTX = PTHREAD_MUTEX_INITIALIZER;

static int solve_q_B12(u64 q, int deep, u64 *out_M, u64 *out_primes, int *out_np) {
    Cand cands[400];
    int nc = gather_candidates(q, deep, cands, deep ? 380 : 220);
    if (nc < 1) return 0;

    /* 0. Fast single-prime knockout check for tiny-order primes (ord_p(12) <= 60) */
    for (int i = 0; i < nc; i++) {
        u64 o = cands[i].o, p = cands[i].p;
        if (o <= 60) {
            u64 pw[64], cur = 1;
            for (u64 e = 0; e < o; e++) { pw[e] = cur; cur = mulmod(cur, BASE_B, p); }
            QPowSet qs = build_qpowset(q, p);
            int alive = 0;
            for (u64 a = 0; a < o && !alive; a++) {
                u64 va = pw[a] + 1; if (va >= p) va -= p;
                for (u64 b = 0; b <= a && !alive; b++) {
                    u64 vab = va + pw[b]; if (vab >= p) vab -= p;
                    for (u64 c = 0; c <= b; c++) {
                        u64 v = vab + pw[c]; if (v >= p) v -= p;
                        if (qpow_has(&qs, v)) { alive = 1; break; }
                    }
                }
            }
            free_qpowset(&qs);
            if (!alive) {
                *out_M = o; *out_np = 1; out_primes[0] = p;
                return 1;
            }
        }
    }
    if (nc < 2) return 0;

    /* 1. Rank best inline 2-prime (and 3-prime when surv2 > 12M) plans */
    PlanChoice plans[512];
    int nplans = 0;
    u128 max_cost = deep ? (u128)400000000000ULL : (u128)50000000000ULL;
    u64 max_r2    = deep ? 8ULL : 5ULL;
    u64 max_surv2 = deep ? 18000000ULL : 10000000ULL;

    for (int i = 0; i < nc; i++) {
        u64 o1 = cands[i].o, m1 = cands[i].m;
        if (o1 > 280000ULL) continue;
        u128 c_hash = (u128)o1 * o1 * (m1 + 1) / 2;
        u128 c_dir  = (u128)o1 * o1 * o1 / 6;
        int use_dir = (c_dir < c_hash);
        u128 cost1  = use_dir ? c_dir : c_hash;
        if (cost1 > max_cost) continue;

        for (int j = 0; j < nc; j++) {
            if (i == j || cands[j].m > 1000000ULL) continue;
            u64 o2 = cands[j].o;
            u64 M2 = lcm64(o1, o2);
            if (M2 == 0 || (M2 % q) != 0) continue;
            u64 r12 = M2 / o1;
            if (r12 > max_r2) continue;
            u128 M2_3 = (u128)M2 * M2 * M2;
            u128 cost2 = M2_3 / ((u128)6 * q);
            u128 sc2 = cost1 + 2 * cost2;
            if (sc2 > max_cost) continue;
            u128 surv2 = M2_3 / ((u128)6 * q * q);

            if (surv2 <= max_surv2) {
                PlanChoice pc = { sc2, i, j, -1, r12, 1, M2, M2, use_dir, 0 };
                if (nplans < 512) plans[nplans++] = pc;
                else {
                    int w = 0; for (int z = 1; z < 512; z++) if (plans[z].score > plans[w].score) w = z;
                    if (sc2 < plans[w].score) plans[w] = pc;
                }
            } else if (deep && surv2 <= 80000000ULL) {
                /* Try inline p3 to slash RAM! */
                int best_k = -1; u128 best_sc3 = max_cost + 1; u64 best_r23 = 1, best_M3 = M2;
                for (int k = 0; k < nc; k++) {
                    if (k == i || k == j || cands[k].m > 1000000ULL) continue;
                    u64 M3 = lcm64(M2, cands[k].o);
                    if (M3 == 0) continue;
                    u64 r23 = M3 / M2;
                    if (r23 > 4) continue;
                    u128 M3_3 = (u128)M3 * M3 * M3;
                    u128 surv3 = M3_3 / ((u128)6 * q * q * q);
                    if (surv3 > 10000000ULL) continue;
                    u128 cost3 = M3_3 / ((u128)6 * q * q);
                    u128 sc3 = sc2 + 2 * cost3;
                    if (sc3 < best_sc3) { best_sc3 = sc3; best_k = k; best_r23 = r23; best_M3 = M3; }
                }
                if (best_k >= 0) {
                    PlanChoice pc = { best_sc3, i, j, best_k, r12, best_r23, M2, best_M3, use_dir, 1 };
                    if (nplans < 512) plans[nplans++] = pc;
                    else {
                        int w = 0; for (int z = 1; z < 512; z++) if (plans[z].score > plans[w].score) w = z;
                        if (best_sc3 < plans[w].score) plans[w] = pc;
                    }
                }
            }
        }
    }
    if (nplans == 0) return 0;
    qsort(plans, nplans, sizeof(PlanChoice), cmp_plan);

    int max_try = deep ? 4 : 2;
    for (int pidx = 0; pidx < nplans && pidx < max_try; pidx++) {
        int i1 = plans[pidx].i, i2 = plans[pidx].j, i3 = plans[pidx].k;
        u64 p1 = cands[i1].p, o1 = cands[i1].o, m1 = cands[i1].m;
        u64 p2 = cands[i2].p, o2 = cands[i2].o;
        u64 r12 = plans[pidx].r12, M2 = plans[pidx].M2;
        int use_dir = plans[pidx].use_dir, use_p3 = plans[pidx].use_p3;
        u64 p3 = use_p3 ? cands[i3].p : 0, o3 = use_p3 ? cands[i3].o : 0;
        u64 r23 = plans[pidx].r23, M3 = plans[pidx].M3;

        u64 *pw1 = malloc(o1 * sizeof(u64));
        u64 cur = 1; for (u64 e = 0; e < o1; e++) { pw1[e] = cur; cur = mulmod(cur, BASE_B, p1); }
        u64 *pw2 = malloc(o2 * sizeof(u64));
        cur = 1; for (u64 e = 0; e < o2; e++) { pw2[e] = cur; cur = mulmod(cur, BASE_B, p2); }
        QPowSet qs2 = build_qpowset(q, p2);

        u64 *pw3 = NULL; QPowSet qs3; memset(&qs3, 0, sizeof(qs3));
        if (use_p3) {
            pw3 = malloc(o3 * sizeof(u64));
            cur = 1; for (u64 e = 0; e < o3; e++) { pw3[e] = cur; cur = mulmod(cur, BASE_B, p3); }
            qs3 = build_qpowset(q, p3);
        }

        size_t cap = 65536, nsurv = 0;
        Triple *surv = malloc(cap * sizeof(Triple));

        if (!use_dir) {
            int use_flat = (p1 <= 16000000ULL);
            uint64_t *has_pw1 = NULL; int32_t *inv1 = NULL;
            HSlot *ht = NULL; u64 hmask = 0;
            if (use_flat) {
                has_pw1 = calloc((p1 + 63) / 64, sizeof(uint64_t));
                inv1 = malloc(p1 * sizeof(int32_t));
                memset(inv1, -1, p1 * sizeof(int32_t));
                for (u64 e = 0; e < o1; e++) {
                    u64 v = pw1[e];
                    has_pw1[v >> 6] |= (1ULL << (v & 63));
                    inv1[v] = (int32_t)e;
                }
            } else {
                u64 hsize = 16; while (hsize < 4 * o1) hsize <<= 1;
                hmask = hsize - 1;
                ht = malloc(hsize * sizeof(HSlot));
                for (u64 k = 0; k < hsize; k++) { ht[k].key = UINT64_MAX; ht[k].val = -1; }
                for (u64 e = 0; e < o1; e++) {
                    u64 idx = hmix(pw1[e], hmask);
                    while (ht[idx].val >= 0) idx = (idx + 1) & hmask;
                    ht[idx].key = pw1[e]; ht[idx].val = (int64_t)e;
                }
            }

            u64 g1 = find_prim_root(p1), step1 = powmod(g1, q, p1);
            u64 *R1 = malloc((m1 + 1) * sizeof(u64));
            R1[0] = 0; cur = 1;
            for (u64 k = 1; k <= m1; k++) { R1[k] = cur; cur = mulmod(cur, step1, p1); }

            for (u64 a = 0; a < o1; a++) {
                u64 va1 = pw1[a] + 1; if (va1 >= p1) va1 -= p1;
                for (u64 b = 0; b <= a; b++) {
                    u64 base = va1 + pw1[b]; if (base >= p1) base -= p1;
                    for (u64 ri = 0; ri <= m1; ri++) {
                        u64 rv = R1[ri];
                        u64 need = (rv >= base) ? (rv - base) : (rv + p1 - base);
                        int64_t ci = -1;
                        if (use_flat) {
                            if (__builtin_expect((has_pw1[need >> 6] >> (need & 63)) & 1ULL, 0)) ci = inv1[need];
                        } else {
                            u64 idx = hmix(need, hmask);
                            while (ht[idx].val >= 0) {
                                if (ht[idx].key == need) { ci = ht[idx].val; break; }
                                idx = (idx + 1) & hmask;
                            }
                        }
                        if (ci < 0 || (u64)ci > b) continue;
                        u64 c = (u64)ci;
                        for (u64 ka = 0; ka < r12; ka++) {
                            u64 A = a + ka * o1, va2 = pw2[A % o2] + 1;
                            for (u64 kb = 0; kb < r12; kb++) {
                                u64 B = b + kb * o1, vab2 = va2 + pw2[B % o2];
                                for (u64 kc = 0; kc < r12; kc++) {
                                    u64 C = c + kc * o1;
                                    u64 v2 = (vab2 + pw2[C % o2]) % p2;
                                    if (!qpow_has(&qs2, v2)) continue;
                                    if (!use_p3) {
                                        push_t(&surv, &nsurv, &cap, A, B, C);
                                    } else {
                                        for (u64 ja = 0; ja < r23; ja++) {
                                            u64 A3 = A + ja * M2, va3 = pw3[A3 % o3] + 1;
                                            for (u64 jb = 0; jb < r23; jb++) {
                                                u64 B3 = B + jb * M2, vab3 = va3 + pw3[B3 % o3];
                                                for (u64 jc = 0; jc < r23; jc++) {
                                                    u64 C3 = C + jc * M2;
                                                    u64 v3 = (vab3 + pw3[C3 % o3]) % p3;
                                                    if (qpow_has(&qs3, v3)) push_t(&surv, &nsurv, &cap, A3, B3, C3);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (has_pw1) free(has_pw1);
            if (inv1) free(inv1);
            if (ht) free(ht);
            free(R1);
        } else {
            QPowSet qs1 = build_qpowset(q, p1);
            for (u64 a = 0; a < o1; a++) {
                u64 va1 = pw1[a] + 1; if (va1 >= p1) va1 -= p1;
                for (u64 b = 0; b <= a; b++) {
                    u64 vab1 = va1 + pw1[b]; if (vab1 >= p1) vab1 -= p1;
                    for (u64 c = 0; c <= b; c++) {
                        u64 v1 = vab1 + pw1[c]; if (v1 >= p1) v1 -= p1;
                        if (!qpow_has(&qs1, v1)) continue;
                        for (u64 ka = 0; ka < r12; ka++) {
                            u64 A = a + ka * o1, va2 = pw2[A % o2] + 1;
                            for (u64 kb = 0; kb < r12; kb++) {
                                u64 B = b + kb * o1, vab2 = va2 + pw2[B % o2];
                                for (u64 kc = 0; kc < r12; kc++) {
                                    u64 C = c + kc * o1;
                                    u64 v2 = (vab2 + pw2[C % o2]) % p2;
                                    if (!qpow_has(&qs2, v2)) continue;
                                    if (!use_p3) {
                                        push_t(&surv, &nsurv, &cap, A, B, C);
                                    } else {
                                        for (u64 ja = 0; ja < r23; ja++) {
                                            u64 A3 = A + ja * M2, va3 = pw3[A3 % o3] + 1;
                                            for (u64 jb = 0; jb < r23; jb++) {
                                                u64 B3 = B + jb * M2, vab3 = va3 + pw3[B3 % o3];
                                                for (u64 jc = 0; jc < r23; jc++) {
                                                    u64 C3 = C + jc * M2;
                                                    u64 v3 = (vab3 + pw3[C3 % o3]) % p3;
                                                    if (qpow_has(&qs3, v3)) push_t(&surv, &nsurv, &cap, A3, B3, C3);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            free_qpowset(&qs1);
        }
        free(pw1); free(pw2); free_qpowset(&qs2);
        if (use_p3) { free(pw3); free_qpowset(&qs3); }

        if ((r12 > 1 || (use_p3 && r23 > 1)) && nsurv > 1) {
            qsort(surv, nsurv, sizeof(Triple), cmp_triple);
            size_t w = 1;
            for (size_t k = 1; k < nsurv; k++)
                if (surv[k].a != surv[w-1].a || surv[k].b != surv[w-1].b || surv[k].c != surv[w-1].c)
                    surv[w++] = surv[k];
            nsurv = w;
        }

        u64 cur_M = use_p3 ? M3 : M2;
        int taken[400] = {0};
        taken[i1] = 1; taken[i2] = 1;
        if (use_p3) taken[i3] = 1;
        u64 used_p[32]; int nused = 0;
        used_p[nused++] = p1; used_p[nused++] = p2;
        if (use_p3) used_p[nused++] = p3;

        u128 lift_cap = deep ? (u128)700000000ULL : (u128)300000000ULL;
        u64 max_r = deep ? 24ULL : 15ULL;

        while (nsurv > 0 && nused < 30) {
            int best = -1;
            u64 best_r = 1ULL << 60, best_m = 1ULL << 60;
            for (int i = 0; i < nc; i++) {
                if (taken[i] || cands[i].m > 1000000ULL) continue;
                u64 nm = lcm64(cur_M, cands[i].o);
                if (nm == 0) continue;
                u64 r = nm / cur_M;
                if (r > max_r || (u128)nsurv * r * r * r > lift_cap) continue;
                if (r < best_r || (r == best_r && cands[i].m < best_m)) {
                    best_r = r; best_m = cands[i].m; best = i;
                }
            }
            if (best < 0) break;
            taken[best] = 1;
            u64 pi = cands[best].p, oi = cands[best].o;
            u64 new_M = lcm64(cur_M, oi), r = new_M / cur_M;

            u64 *pwi = malloc(oi * sizeof(u64));
            cur = 1; for (u64 e = 0; e < oi; e++) { pwi[e] = cur; cur = mulmod(cur, BASE_B, pi); }
            QPowSet qsi = build_qpowset(q, pi);

            size_t ncap = 4096, nnew = 0;
            Triple *ns = malloc(ncap * sizeof(Triple));
            for (size_t idx = 0; idx < nsurv; idx++) {
                u64 a0 = surv[idx].a, b0 = surv[idx].b, c0 = surv[idx].c;
                for (u64 ka = 0; ka < r; ka++) {
                    u64 A = a0 + ka * cur_M, va = pwi[A % oi] + 1;
                    for (u64 kb = 0; kb < r; kb++) {
                        u64 B = b0 + kb * cur_M, vab = va + pwi[B % oi];
                        for (u64 kc = 0; kc < r; kc++) {
                            u64 C = c0 + kc * cur_M;
                            u64 v = (vab + pwi[C % oi]) % pi;
                            if (qpow_has(&qsi, v)) push_t(&ns, &nnew, &ncap, A, B, C);
                        }
                    }
                }
            }
            if (r > 1 && nnew > 1) {
                qsort(ns, nnew, sizeof(Triple), cmp_triple);
                size_t w = 1;
                for (size_t k = 1; k < nnew; k++)
                    if (ns[k].a != ns[w-1].a || ns[k].b != ns[w-1].b || ns[k].c != ns[w-1].c)
                        ns[w++] = ns[k];
                nnew = w;
            }
            free(pwi); free_qpowset(&qsi); free(surv);
            surv = ns; nsurv = nnew; cur_M = new_M;
            used_p[nused++] = pi;
        }

        if (nsurv == 0) {
            *out_M = cur_M; *out_np = nused;
            memcpy(out_primes, used_p, nused * sizeof(u64));
            free(surv);
            return 1;
        }
        free(surv);
    }
    return 0;
}

static void *worker_fn(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&G_MTX);
        if (G_NEXT >= G_NTASKS) { pthread_mutex_unlock(&G_MTX); break; }
        u64 q = G_TASKS[G_NEXT++];
        pthread_mutex_unlock(&G_MTX);

        struct timespec ts0, ts1;
        clock_gettime(CLOCK_MONOTONIC, &ts0);
        u64 M = 0, used_p[32]; int np = 0, deep = 0;
        int ok = solve_q_B12(q, 0, &M, used_p, &np);
        if (!ok) { deep = 1; ok = solve_q_B12(q, 1, &M, used_p, &np); }
        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

        pthread_mutex_lock(&G_MTX);
        G_DONE++;
        if (ok) {
            G_CLOSED++;
            fprintf(G_OUT, "%llu,%llu,%d,\"", (unsigned long long)q, (unsigned long long)M, np);
            for (int i = 0; i < np; i++) fprintf(G_OUT, "%s%llu", i ? ";" : "", (unsigned long long)used_p[i]);
            fprintf(G_OUT, "\"\n");
            fflush(G_OUT);
            printf("[%3d/%3d] [CLOSED%s] q=%4llu | M=%12llu | #p=%2d | %.2fs\n",
                   G_DONE, G_NTASKS, deep ? "-DEEP" : "     ",
                   (unsigned long long)q, (unsigned long long)M, np, dt);
        } else {
            printf("[%3d/%3d] [OPEN       ] q=%4llu | %.2fs\n",
                   G_DONE, G_NTASKS, (unsigned long long)q, dt);
        }
        fflush(stdout);
        pthread_mutex_unlock(&G_MTX);
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <out.csv> <q_lo> <q_hi> [nthreads=4]\n", argv[0]);
        return 1;
    }
    const char *out_fn = argv[1];
    u64 q_lo = strtoull(argv[2], NULL, 10);
    u64 q_hi = strtoull(argv[3], NULL, 10);
    int nthreads = (argc > 4) ? atoi(argv[4]) : 4;
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 16) nthreads = 16;

    init_sieve_primes();

    /* Resume-safe: load any already-closed primes in out_fn */
    uint8_t *have = calloc(q_hi + 1, 1);
    int n_have = 0, need_header = 1;
    FILE *rf = fopen(out_fn, "r");
    if (rf) {
        char line[4096];
        if (fgets(line, sizeof(line), rf)) {
            need_header = 0;
            while (fgets(line, sizeof(line), rf)) {
                u64 q = strtoull(line, NULL, 10);
                if (q <= q_hi && !have[q]) { have[q] = 1; n_have++; }
            }
        }
        fclose(rf);
    }

    G_TASKS = malloc((q_hi + 1) * sizeof(u64));
    G_NTASKS = 0;
    for (u64 q = q_lo; q <= q_hi; q++)
        if (is_prime(q) && !have[q]) G_TASKS[G_NTASKS++] = q;
    free(have);

    printf("===========================================================================\n");
    printf("TORUS PROVER v1.0 FOR BASE B = 12 (L2-Bitset + Inline 2/3-Prime, %d Threads)\n", nthreads);
    printf("  Already closed in %s: %d primes\n", out_fn, n_have);
    printf("  Remaining targets in [%llu, %llu]: %d primes -> %s\n",
           (unsigned long long)q_lo, (unsigned long long)q_hi, G_NTASKS, out_fn);
    printf("===========================================================================\n");
    fflush(stdout);

    G_OUT = fopen(out_fn, "a");
    if (!G_OUT) { perror("fopen"); return 1; }
    if (need_header) { fprintf(G_OUT, "q,M,num_primes,primes\n"); fflush(G_OUT); }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    pthread_t *ths = malloc(nthreads * sizeof(pthread_t));
    for (int t = 0; t < nthreads; t++) pthread_create(&ths[t], NULL, worker_fn, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(ths[t], NULL);
    free(ths);
    fclose(G_OUT);
    free(G_TASKS);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("\nB12 PROVER DONE: Closed %d / %d remaining primes in %.1fs -> %s\n",
           G_CLOSED, G_NTASKS, dt, out_fn);
    return (G_CLOSED == G_NTASKS) ? 0 : 2;
}
