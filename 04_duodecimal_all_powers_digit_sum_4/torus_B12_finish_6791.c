#define _POSIX_C_SOURCE 200809L
/*
 * ============================================================================
 * torus_B12_finish_6791.c — 4-Thread L2-Bitset Ultra-Finisher for q = 6791
 * Closes the FINAL 1 remaining prime of Base B = 12 (934 / 934 = 100.0%!)
 *
 * Plan (ALL p1, p2, p3 have r = 1, ZERO lifting in Stage 1, < 2 MB RAM!):
 *   p1 = 1,195,217     (L = 16, o1 = 108,656, m1 = 176 -> 150 KB L2 bitset!)
 *   p2 = 1,303,873     (L = 16, r = 1 -> 163 KB L2 bitset!)
 *   p3 = 25,398,341    (L = 4 | 16, r = 1 -> 3.17 MB L3 bitset -> ~683 surv!)
 *   p4 = 217,313       (L = 32, r = 2 -> 27 KB L1 bitset -> ~0-1 surv!)
 *   p5 = 3,824,473,889 (L = 32, r = 1 -> guaranteed 0 survivors!)
 *   p6 = 543,281       (L = 80, spare backup)
 *
 * Compile (macOS / Linux):
 *   clang -O3 -std=c11 -pthread torus_B12_finish_6791.c -o torus_B12_finish_6791
 *
 * Run (appends q=6791 directly to witnesses_B12_7_7351.csv using 4 threads):
 *   caffeinate -di ./torus_B12_finish_6791 witnesses_B12_7_7351.csv 4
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

static inline u64 mulmod(u64 a, u64 b, u64 m) { return (u64)(((u128)a * b) % m); }
static u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1 % m; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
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
static u64 lcm64(u64 a, u64 b) { return (a / gcd64(a, b)) * b; }

static u64 ordB(u64 p) {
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
    u64 g = find_prim_root(p), step = powmod(g, q, p);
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
        u64 sz = 16; while (sz < 4 * (qs.m + 1)) sz <<= 1;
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

typedef struct { u64 a, b, c; } Triple;
static int cmp_triple(const void *x, const void *y) {
    const Triple *A = (const Triple*)x, *B = (const Triple*)y;
    if (A->a != B->a) return (A->a < B->a) ? -1 : 1;
    if (A->b != B->b) return (A->b < B->b) ? -1 : 1;
    if (A->c != B->c) return (A->c < B->c) ? -1 : 1;
    return 0;
}

typedef struct {
    u64 q, p1, o1, m1, p2, o2, p3, o3;
    const u64 *pw1, *R1, *pw2, *pw3;
    const uint64_t *has_pw1;
    const int32_t *inv1;
    const QPowSet *qs2, *qs3;
    u64 next_a, done_a, a_limit;
    struct timespec t0;
    pthread_mutex_t mtx;
} Ctx;

typedef struct {
    Ctx *ctx;
    Triple *buf;
    size_t len, cap;
} TRes;

static void *worker(void *arg) {
    TRes *tr = (TRes*)arg;
    Ctx *ctx = tr->ctx;
    u64 p1 = ctx->p1, o1 = ctx->o1, m1 = ctx->m1;
    u64 p2 = ctx->p2, p3 = ctx->p3, o3 = ctx->o3;
    const u64 *pw1 = ctx->pw1, *R1 = ctx->R1, *pw2 = ctx->pw2, *pw3 = ctx->pw3;
    const uint64_t *has_pw1 = ctx->has_pw1;
    const int32_t *inv1 = ctx->inv1;
    const QPowSet *qs2 = ctx->qs2, *qs3 = ctx->qs3;
    const u64 CHUNK = 64;

    for (;;) {
        pthread_mutex_lock(&ctx->mtx);
        u64 a0 = ctx->next_a;
        if (a0 >= ctx->a_limit) { pthread_mutex_unlock(&ctx->mtx); break; }
        u64 a1 = a0 + CHUNK; if (a1 > ctx->a_limit) a1 = ctx->a_limit;
        ctx->next_a = a1;
        pthread_mutex_unlock(&ctx->mtx);

        for (u64 a = a0; a < a1; a++) {
            u64 va1 = pw1[a] + 1; if (va1 >= p1) va1 -= p1;
            u64 va2 = pw2[a] + 1; if (va2 >= p2) va2 -= p2;
            u64 va3 = pw3[a % o3] + 1;
            for (u64 b = 0; b <= a; b++) {
                u64 base = va1 + pw1[b]; if (base >= p1) base -= p1;
                u64 vab2 = va2 + pw2[b]; if (vab2 >= p2) vab2 -= p2;
                for (u64 ri = 0; ri <= m1; ri++) {
                    u64 rv = R1[ri];
                    u64 need = (rv >= base) ? (rv - base) : (rv + p1 - base);
                    if (__builtin_expect((has_pw1[need >> 6] >> (need & 63)) & 1ULL, 0)) {
                        int32_t ci = inv1[need];
                        if (ci >= 0 && (u64)ci <= b) {
                            u64 c = (u64)ci;
                            /* Inline p2 (o2 == o1, ZERO modulos, L2 bitset!) */
                            u64 v2 = vab2 + pw2[c]; if (v2 >= p2) v2 -= p2;
                            if (__builtin_expect(qpow_has(qs2, v2), 0)) {
                                /* Inline p3 (o3 | o1, L3 bitset -> ~683 total survivors!) */
                                u64 v3 = (va3 + pw3[b % o3] + pw3[c % o3]) % p3;
                                if (qpow_has(qs3, v3)) {
                                    if (tr->len == tr->cap) {
                                        tr->cap = tr->cap ? tr->cap * 2 : 1024;
                                        tr->buf = realloc(tr->buf, tr->cap * sizeof(Triple));
                                    }
                                    tr->buf[tr->len++] = (Triple){ a, b, c };
                                }
                            }
                        }
                    }
                }
            }
        }

        pthread_mutex_lock(&ctx->mtx);
        ctx->done_a += (a1 - a0);
        if (ctx->done_a == ctx->a_limit || (a1 % 2048 < CHUNK)) {
            struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
            double dt = (ts.tv_sec - ctx->t0.tv_sec) + 1e-9 * (ts.tv_nsec - ctx->t0.tv_nsec);
            double pct = 100.0 * (double)ctx->done_a * (double)ctx->done_a / ((double)o1 * (double)o1);
            if (pct > 100.0) pct = 100.0;
            printf("  q=6791 progress: a=%6llu/%6llu (~%5.1f%% work) | %.1fs\r",
                   (unsigned long long)ctx->done_a, (unsigned long long)ctx->a_limit, pct, dt);
            fflush(stdout);
        }
        pthread_mutex_unlock(&ctx->mtx);
    }
    return NULL;
}

int main(int argc, char **argv) {
    const char *out_fn = (argc > 1) ? argv[1] : "witnesses_B12_7_7351.csv";
    int nthreads = (argc > 2) ? atoi(argv[2]) : 4;
    u64 bench_lim = (argc > 3) ? strtoull(argv[3], NULL, 10) : 0; /* 0 = full proof! */
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 16) nthreads = 16;

    const u64 q = 6791ULL;
    const u64 plist[6] = { 1195217ULL, 1303873ULL, 25398341ULL, 217313ULL, 3824473889ULL, 543281ULL };
    const int np_all = 6;
    u64 orders[6];
    for (int i = 0; i < np_all; i++) {
        if (!is_prime(plist[i]) || (plist[i] - 1) % q != 0) { fprintf(stderr, "Bad prime!\n"); return 1; }
        orders[i] = ordB(plist[i]);
    }
    u64 p1 = plist[0], o1 = orders[0], m1 = (p1 - 1) / q;
    u64 p2 = plist[1], o2 = orders[1];
    u64 p3 = plist[2], o3 = orders[2];
    if (o2 != o1 || (o1 % o3) != 0) { fprintf(stderr, "Order mismatch!\n"); return 1; }

    printf("===========================================================================\n");
    printf("TORUS B12 ULTRA-FINISHER FOR FINAL PRIME q = 6791 (%d Threads)\n", nthreads);
    printf("  Stage 1 (r=1, ZERO lifting, < 4 MB RAM): p1=%llu, p2=%llu, p3=%llu\n",
           (unsigned long long)p1, (unsigned long long)p2, (unsigned long long)p3);
    printf("===========================================================================\n");
    fflush(stdout);

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    u64 *pw1 = malloc(o1 * sizeof(u64));
    uint64_t *has_pw1 = calloc((p1 + 63) / 64, sizeof(uint64_t));
    int32_t *inv1 = malloc(p1 * sizeof(int32_t));
    memset(inv1, -1, p1 * sizeof(int32_t));
    u64 cur = 1;
    for (u64 e = 0; e < o1; e++) {
        pw1[e] = cur;
        has_pw1[cur >> 6] |= (1ULL << (cur & 63));
        inv1[cur] = (int32_t)e;
        cur = mulmod(cur, BASE_B, p1);
    }
    u64 g1 = find_prim_root(p1), step1 = powmod(g1, q, p1);
    u64 *R1 = malloc((m1 + 1) * sizeof(u64));
    R1[0] = 0; cur = 1;
    for (u64 i = 1; i <= m1; i++) { R1[i] = cur; cur = mulmod(cur, step1, p1); }

    u64 *pw2 = malloc(o2 * sizeof(u64));
    cur = 1; for (u64 e = 0; e < o2; e++) { pw2[e] = cur; cur = mulmod(cur, BASE_B, p2); }
    QPowSet qs2 = build_qpowset(q, p2);

    u64 *pw3 = malloc(o3 * sizeof(u64));
    cur = 1; for (u64 e = 0; e < o3; e++) { pw3[e] = cur; cur = mulmod(cur, BASE_B, p3); }
    QPowSet qs3 = build_qpowset(q, p3);

    Ctx ctx; memset(&ctx, 0, sizeof(ctx));
    ctx.q = q; ctx.p1 = p1; ctx.o1 = o1; ctx.m1 = m1;
    ctx.p2 = p2; ctx.o2 = o2; ctx.p3 = p3; ctx.o3 = o3;
    ctx.pw1 = pw1; ctx.R1 = R1; ctx.pw2 = pw2; ctx.pw3 = pw3;
    ctx.has_pw1 = has_pw1; ctx.inv1 = inv1; ctx.qs2 = &qs2; ctx.qs3 = &qs3;
    ctx.a_limit = (bench_lim > 0 && bench_lim < o1) ? bench_lim : o1;
    ctx.t0 = t0;
    pthread_mutex_init(&ctx.mtx, NULL);

    pthread_t *ths = malloc(nthreads * sizeof(pthread_t));
    TRes *trs = calloc(nthreads, sizeof(TRes));
    for (int t = 0; t < nthreads; t++) {
        trs[t].ctx = &ctx;
        pthread_create(&ths[t], NULL, worker, &trs[t]);
    }
    for (int t = 0; t < nthreads; t++) pthread_join(ths[t], NULL);
    free(ths);
    pthread_mutex_destroy(&ctx.mtx);

    free(pw1); free(has_pw1); free(inv1); free(R1);
    free(pw2); free_qpowset(&qs2);
    free(pw3); free_qpowset(&qs3);

    size_t nsurv = 0;
    for (int t = 0; t < nthreads; t++) nsurv += trs[t].len;
    Triple *surv = malloc((nsurv ? nsurv : 1) * sizeof(Triple));
    size_t pos = 0;
    for (int t = 0; t < nthreads; t++) {
        if (trs[t].len) { memcpy(surv + pos, trs[t].buf, trs[t].len * sizeof(Triple)); pos += trs[t].len; free(trs[t].buf); }
    }
    free(trs);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt1 = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("\n  Stage 1 done in %.2fs: %zu survivors mod M=%llu (after 3 primes).\n",
           dt1, nsurv, (unsigned long long)o1);
    fflush(stdout);

    if (bench_lim > 0) {
        double frac = ((double)bench_lim * (double)bench_lim) / ((double)o1 * (double)o1);
        printf("  BENCHMARK ONLY (%.2f%% work): estimated full wall time = %.1fs (%.1f min)\n",
               100.0 * frac, dt1 / frac, (dt1 / frac) / 60.0);
        free(surv);
        return 0;
    }

    u64 cur_M = o1;
    int used_n = 3;
    for (int i = 3; i < np_all && nsurv > 0; i++) {
        u64 pi = plist[i], oi = orders[i];
        u64 new_M = lcm64(cur_M, oi), r = new_M / cur_M;
        u64 *pwi = malloc(oi * sizeof(u64));
        cur = 1; for (u64 e = 0; e < oi; e++) { pwi[e] = cur; cur = mulmod(cur, BASE_B, pi); }
        QPowSet qsi = build_qpowset(q, pi);

        size_t ncap = 1024, nnew = 0;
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
                        if (qpow_has(&qsi, v)) {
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
            for (size_t k = 1; k < nnew; k++)
                if (ns[k].a != ns[w-1].a || ns[k].b != ns[w-1].b || ns[k].c != ns[w-1].c)
                    ns[w++] = ns[k];
            nnew = w;
        }
        free(pwi); free_qpowset(&qsi); free(surv);
        surv = ns; nsurv = nnew; cur_M = new_M; used_n = i + 1;
        printf("  + p[%d]=%llu (r=%llu) -> %zu survivors (M=%llu)\n",
               used_n, (unsigned long long)pi, (unsigned long long)r, nsurv, (unsigned long long)cur_M);
        fflush(stdout);
    }
    free(surv);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    if (nsurv == 0) {
        /* Append to out_fn only if q=6791 is not already present */
        int already = 0;
        FILE *rf = fopen(out_fn, "r");
        if (rf) {
            char line[4096];
            if (fgets(line, sizeof(line), rf))
                while (fgets(line, sizeof(line), rf))
                    if (strtoull(line, NULL, 10) == q) { already = 1; break; }
            fclose(rf);
        }
        if (!already) {
            FILE *wf = fopen(out_fn, "a");
            if (!wf) { perror("fopen"); return 1; }
            fprintf(wf, "%llu,%llu,%d,\"", (unsigned long long)q, (unsigned long long)cur_M, used_n);
            for (int i = 0; i < used_n; i++)
                fprintf(wf, "%s%llu", i ? ";" : "", (unsigned long long)plist[i]);
            fprintf(wf, "\"\n");
            fclose(wf);
        }
        printf("===========================================================================\n");
        printf("[CLOSED!] q=6791 | M=%llu | #p=%d | %.1fs -> appended to %s\n",
               (unsigned long long)cur_M, used_n, dt, out_fn);
        printf("===========================================================================\n");
        return 0;
    }
    printf("[STILL OPEN] q=6791: %zu survivors remain!\n", nsurv);
    return 2;
}
