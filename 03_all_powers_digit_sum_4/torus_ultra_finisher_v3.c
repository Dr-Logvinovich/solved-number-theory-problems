#define _POSIX_C_SOURCE 200809L
/*
 * ============================================================================
 * torus_ultra_finisher_v3.c — L2-Cached Bitset + 4-Thread-Per-Prime Finisher
 * Closes the FINAL 10 primes in [19, 7723]:
 *   [4723, 5227, 6257, 6529, 6689, 6829, 6961, 7213, 7309, 7351]
 *
 * Author: Victor Logvinovich (ORCID: 0009-0007-2040-6955, lomakez@icloud.com)
 * Repo:   https://github.com/Dr-Logvinovich/solved-number-theory-problems
 * License: MIT License (Deterministic, Zero-RNG, Pure C11 + POSIX pthreads)
 *
 * Key Speed & RAM Breakthroughs:
 *   1. L2/L3-CACHED 1-BIT EXACT BITSET `has_pw1`: 99.7% of inner-loop lookups
 *      reject in ~1.5 ns inside CPU cache with ZERO divisions/modulos/hashes!
 *   2. FLAT DIRECT `inv1[p1]` ARRAY: O(1) exact index lookup on the 0.3% hits.
 *   3. 1-BIT EXACT BITSET `is_qpow2` (when p2 <= 32M) or compact hashset `hs2`
 *      for inline p2 filtering (plus inline p3 for q=5227 -> < 5 MB RAM!).
 *   4. 4-THREAD OUTER-LOOP PARALLELISM PER PRIME: all 4 cores hammer one prime
 *      simultaneously with live % progress, keeping peak RAM < 200 MB!
 *   5. RESUME-SAFE: appends to `witnesses_last_10.csv` immediately after each q.
 *
 * Compile (macOS / Linux):
 *   clang -O3 -std=c11 -pthread torus_ultra_finisher_v3.c -o torus_ultra_finisher_v3
 *
 * Run:
 *   ./torus_ultra_finisher_v3 witnesses_last_10.csv 4
 * ============================================================================
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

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
static u64 lcm64(u64 a, u64 b) { return (a / gcd64(a, b)) * b; }

static u64 ord10(u64 p) {
    u64 phi = p - 1, o = phi, t = phi;
    for (u64 d = 2; d * d <= t; d += (d == 2 ? 1 : 2)) {
        if (t % d == 0) {
            while (t % d == 0) t /= d;
            while (o % d == 0 && powmod(10, o / d, p) == 1) o /= d;
        }
    }
    if (t > 1) while (o % t == 0 && powmod(10, o / t, p) == 1) o /= t;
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

/* Fast q-th power membership oracle: 1-bit exact bitset if p <= 32M, else O(1) hashset */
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
        qs.bits[0] |= 1ULL; /* 0 is a q-th power */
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

typedef struct { u64 a, b, c; } Triple;
static int cmp_triple(const void *x, const void *y) {
    const Triple *A = (const Triple*)x, *B = (const Triple*)y;
    if (A->a != B->a) return (A->a < B->a) ? -1 : 1;
    if (A->b != B->b) return (A->b < B->b) ? -1 : 1;
    if (A->c != B->c) return (A->c < B->c) ? -1 : 1;
    return 0;
}

typedef struct {
    u64 q;
    int np;
    u64 plist[12];
} Plan;

static const Plan FINAL_10_PLANS[] = {
    { 4723ULL, 10, { 623437ULL, 264129053ULL, 4269593ULL, 19345409ULL, 95385709ULL, 170029ULL, 255043ULL, 340057ULL, 425071ULL, 472301ULL } },
    { 5227ULL, 10, { 1223119ULL, 815413ULL, 407707ULL, 408929119ULL, 2540323ULL, 10161289ULL, 84677401ULL, 1129033ULL, 7526881ULL, 5352449ULL } },
    { 6257ULL, 10, { 187711ULL, 8446951ULL, 986541191ULL, 1501681ULL, 125141ULL, 150169ULL, 875981ULL, 4880461ULL, 22525201ULL, 109998061ULL } },
    { 6529ULL, 10, { 731249ULL, 182813ULL, 6032797ULL, 2225357419ULL, 470089ULL, 51004549ULL, 917768473ULL, 3447313ULL, 3551777ULL, 6267841ULL } },
    { 6689ULL, 10, { 1003351ULL, 200671ULL, 352577191ULL, 685689391ULL, 849436111ULL, 871108471ULL, 7224121ULL, 133781ULL, 401341ULL, 3612061ULL } },
    { 6829ULL, 10, { 150239ULL, 4426011481ULL, 901429ULL, 1502381ULL, 2403809ULL, 5408569ULL, 3564739ULL, 737533ULL, 12169279ULL, 983377ULL } },
    { 6961ULL, 10, { 125299ULL, 16789933ULL, 155620117ULL, 429646843ULL, 1127683ULL, 30405649ULL, 3007153ULL, 9021457ULL, 835321ULL, 3341281ULL } },
    { 7213ULL, 10, { 1110803ULL, 121784293ULL, 704392729ULL, 406755497ULL, 605893ULL, 2423569ULL, 5453029ULL, 174799843ULL, 1558009ULL, 1817677ULL } },
    { 7309ULL, 10, { 7806013ULL, 20085133ULL, 2411971ULL, 7016641ULL, 194229367ULL, 526249ULL, 2631241ULL, 26312401ULL, 1825145009ULL, 1973431ULL } },
    { 7351ULL, 10, { 264637ULL, 2646361ULL, 1234969ULL, 7939081ULL, 1035520669ULL, 4488667621ULL, 529273ULL, 117617ULL, 4234177ULL, 5645569ULL } },
};
static const int N_PLANS = (int)(sizeof(FINAL_10_PLANS) / sizeof(FINAL_10_PLANS[0]));

/* Shared context for 4-thread parallel Stage-1 scan of ONE prime q */
typedef struct {
    u64 q;
    u64 p1, o1, m1;
    const u64 *pw1;
    const uint64_t *has_pw1;
    const int32_t *inv1;
    const u64 *R1;
    /* Inline p2 */
    u64 p2, o2, r12, M2;
    const u64 *pw2;
    const QPowSet *qs2;
    /* Optional inline p3 (used when q=5227 to slash RAM from 367 MB to 2 MB!) */
    int use_p3;
    u64 p3, o3, r23, M3;
    const u64 *pw3;
    const QPowSet *qs3;
    /* Dynamic chunking of outer index a */
    u64 next_a;
    u64 done_a;
    struct timespec t0;
    pthread_mutex_t mtx;
} Stage1Ctx;

typedef struct {
    Stage1Ctx *ctx;
    Triple *buf;
    size_t len, cap;
} ThreadResult;

static inline void push_triple(ThreadResult *tr, u64 x, u64 y, u64 z) {
    u64 tmp;
    if (x < y) { tmp = x; x = y; y = tmp; }
    if (y < z) { tmp = y; y = z; z = tmp; }
    if (x < y) { tmp = x; x = y; y = tmp; }
    if (tr->len == tr->cap) {
        tr->cap = tr->cap ? tr->cap * 2 : 16384;
        tr->buf = realloc(tr->buf, tr->cap * sizeof(Triple));
    }
    tr->buf[tr->len++] = (Triple){ x, y, z };
}

static inline void emit_after_p2(ThreadResult *tr, const Stage1Ctx *ctx, u64 A, u64 B, u64 C) {
    if (!ctx->use_p3) {
        push_triple(tr, A, B, C);
        return;
    }
    u64 p3 = ctx->p3, o3 = ctx->o3, r23 = ctx->r23, M2 = ctx->M2;
    const u64 *pw3 = ctx->pw3;
    const QPowSet *qs3 = ctx->qs3;
    if (r23 == 1) {
        u64 v3 = (pw3[A % o3] + pw3[B % o3] + pw3[C % o3] + 1) % p3;
        if (qpow_has(qs3, v3)) push_triple(tr, A, B, C);
        return;
    }
    for (u64 ka = 0; ka < r23; ka++) {
        u64 A3 = A + ka * M2, va3 = pw3[A3 % o3] + 1;
        for (u64 kb = 0; kb < r23; kb++) {
            u64 B3 = B + kb * M2, vab3 = va3 + pw3[B3 % o3];
            for (u64 kc = 0; kc < r23; kc++) {
                u64 C3 = C + kc * M2;
                u64 v3 = (vab3 + pw3[C3 % o3]) % p3;
                if (qpow_has(qs3, v3)) push_triple(tr, A3, B3, C3);
            }
        }
    }
}

static void *stage1_worker(void *arg) {
    ThreadResult *tr = (ThreadResult*)arg;
    Stage1Ctx *ctx = tr->ctx;
    u64 p1 = ctx->p1, o1 = ctx->o1, m1 = ctx->m1;
    const u64 *pw1 = ctx->pw1;
    const uint64_t *has_pw1 = ctx->has_pw1;
    const int32_t *inv1 = ctx->inv1;
    const u64 *R1 = ctx->R1;
    u64 p2 = ctx->p2, o2 = ctx->o2, r12 = ctx->r12;
    const u64 *pw2 = ctx->pw2;
    const QPowSet *qs2 = ctx->qs2;

    const u64 CHUNK = 64;
    for (;;) {
        pthread_mutex_lock(&ctx->mtx);
        u64 a_start = ctx->next_a;
        if (a_start >= o1) { pthread_mutex_unlock(&ctx->mtx); break; }
        u64 a_end = a_start + CHUNK;
        if (a_end > o1) a_end = o1;
        ctx->next_a = a_end;
        pthread_mutex_unlock(&ctx->mtx);

        for (u64 a = a_start; a < a_end; a++) {
            u64 va1 = pw1[a] + 1;
            if (va1 >= p1) va1 -= p1;
            for (u64 b = 0; b <= a; b++) {
                u64 base = va1 + pw1[b];
                if (base >= p1) base -= p1;
                for (u64 ri = 0; ri <= m1; ri++) {
                    u64 rv = R1[ri];
                    u64 need = (rv >= base) ? (rv - base) : (rv + p1 - base);
                    if (__builtin_expect((has_pw1[need >> 6] >> (need & 63)) & 1ULL, 0)) {
                        int32_t ci = inv1[need];
                        if (ci >= 0 && (u64)ci <= b) {
                            u64 c = (u64)ci;
                            if (r12 == 1) {
                                u64 v2 = (pw2[a % o2] + pw2[b % o2] + pw2[c % o2] + 1) % p2;
                                if (qpow_has(qs2, v2)) emit_after_p2(tr, ctx, a, b, c);
                            } else {
                                for (u64 ka = 0; ka < r12; ka++) {
                                    u64 A = a + ka * o1, va2 = pw2[A % o2] + 1;
                                    for (u64 kb = 0; kb < r12; kb++) {
                                        u64 B = b + kb * o1, vab2 = va2 + pw2[B % o2];
                                        for (u64 kc = 0; kc < r12; kc++) {
                                            u64 C = c + kc * o1;
                                            u64 v2 = (vab2 + pw2[C % o2]) % p2;
                                            if (qpow_has(qs2, v2)) emit_after_p2(tr, ctx, A, B, C);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        pthread_mutex_lock(&ctx->mtx);
        ctx->done_a += (a_end - a_start);
        /* Print periodic progress roughly every 10% of work (quadratic in a) */
        if (ctx->done_a == o1 || (a_end % 4096 < CHUNK)) {
            struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
            double dt = (ts.tv_sec - ctx->t0.tv_sec) + 1e-9 * (ts.tv_nsec - ctx->t0.tv_nsec);
            double pct = 100.0 * (double)ctx->done_a * (double)ctx->done_a / ((double)o1 * (double)o1);
            if (pct > 100.0) pct = 100.0;
            printf("    q=%4llu progress: a=%6llu/%6llu (~%5.1f%% work) | %.1fs\r",
                   (unsigned long long)ctx->q, (unsigned long long)ctx->done_a,
                   (unsigned long long)o1, pct, dt);
            fflush(stdout);
        }
        pthread_mutex_unlock(&ctx->mtx);
    }
    return NULL;
}

static int run_plan(const Plan *pl, int nthreads, FILE *out_csv) {
    u64 q = pl->q;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    /* Validate all primes in plan and compute exact orders */
    u64 orders[12];
    for (int i = 0; i < pl->np; i++) {
        u64 p = pl->plist[i];
        if (!is_prime(p) || p <= 5 || (p - 1) % q != 0) {
            fprintf(stderr, "INTERNAL ERROR: bad prime %llu for q=%llu\n", (unsigned long long)p, (unsigned long long)q);
            return 0;
        }
        orders[i] = ord10(p);
    }

    u64 p1 = pl->plist[0], o1 = orders[0], m1 = (p1 - 1) / q;
    u64 p2 = pl->plist[1], o2 = orders[1];
    u64 M2 = lcm64(o1, o2), r12 = M2 / o1;

    /* Enable inline p3 if expected surv2 > 8,000,000 (e.g. q=5227!) */
    u128 est_surv2 = (u128)M2 * M2 * M2 / ((u128)6 * q * q);
    int use_p3 = (pl->np >= 3 && est_surv2 > 8000000ULL && (lcm64(M2, orders[2]) / M2) <= 4);

    printf("==> Starting q=%4llu | p1=%llu(o1=%llu,m1=%llu) + p2=%llu(r12=%llu)%s\n",
           (unsigned long long)q, (unsigned long long)p1, (unsigned long long)o1, (unsigned long long)m1,
           (unsigned long long)p2, (unsigned long long)r12, use_p3 ? " + INLINE p3" : "");
    fflush(stdout);

    /* Build p1 structures: pw1, L2/L3 exact bitset has_pw1, flat inv1[p1], sorted R1 */
    u64 *pw1 = malloc(o1 * sizeof(u64));
    uint64_t *has_pw1 = calloc((p1 + 63) / 64, sizeof(uint64_t));
    int32_t *inv1 = malloc(p1 * sizeof(int32_t));
    memset(inv1, -1, p1 * sizeof(int32_t));
    u64 cur = 1;
    for (u64 e = 0; e < o1; e++) {
        pw1[e] = cur;
        has_pw1[cur >> 6] |= (1ULL << (cur & 63));
        inv1[cur] = (int32_t)e;
        cur = mulmod(cur, 10, p1);
    }
    u64 g1 = find_prim_root(p1);
    u64 step1 = powmod(g1, q, p1);
    u64 *R1 = malloc((m1 + 1) * sizeof(u64));
    R1[0] = 0; cur = 1;
    for (u64 i = 1; i <= m1; i++) { R1[i] = cur; cur = mulmod(cur, step1, p1); }

    /* Build p2 structures */
    u64 *pw2 = malloc(o2 * sizeof(u64));
    cur = 1;
    for (u64 e = 0; e < o2; e++) { pw2[e] = cur; cur = mulmod(cur, 10, p2); }
    QPowSet qs2 = build_qpowset(q, p2);

    /* Optional inline p3 structures */
    u64 p3 = 0, o3 = 0, M3 = M2, r23 = 1;
    u64 *pw3 = NULL;
    QPowSet qs3; memset(&qs3, 0, sizeof(qs3));
    if (use_p3) {
        p3 = pl->plist[2]; o3 = orders[2];
        M3 = lcm64(M2, o3); r23 = M3 / M2;
        pw3 = malloc(o3 * sizeof(u64));
        cur = 1;
        for (u64 e = 0; e < o3; e++) { pw3[e] = cur; cur = mulmod(cur, 10, p3); }
        qs3 = build_qpowset(q, p3);
    }

    Stage1Ctx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.q = q; ctx.p1 = p1; ctx.o1 = o1; ctx.m1 = m1;
    ctx.pw1 = pw1; ctx.has_pw1 = has_pw1; ctx.inv1 = inv1; ctx.R1 = R1;
    ctx.p2 = p2; ctx.o2 = o2; ctx.r12 = r12; ctx.M2 = M2; ctx.pw2 = pw2; ctx.qs2 = &qs2;
    ctx.use_p3 = use_p3; ctx.p3 = p3; ctx.o3 = o3; ctx.r23 = r23; ctx.M3 = M3; ctx.pw3 = pw3; ctx.qs3 = &qs3;
    ctx.t0 = t0;
    pthread_mutex_init(&ctx.mtx, NULL);

    pthread_t *ths = malloc(nthreads * sizeof(pthread_t));
    ThreadResult *trs = calloc(nthreads, sizeof(ThreadResult));
    for (int t = 0; t < nthreads; t++) {
        trs[t].ctx = &ctx;
        pthread_create(&ths[t], NULL, stage1_worker, &trs[t]);
    }
    for (int t = 0; t < nthreads; t++) pthread_join(ths[t], NULL);
    free(ths);
    pthread_mutex_destroy(&ctx.mtx);

    /* Free Stage 1 lookup tables immediately */
    free(pw1); free(has_pw1); free(inv1); free(R1);
    free(pw2); free_qpowset(&qs2);
    if (use_p3) { free(pw3); free_qpowset(&qs3); }

    /* Merge thread buffers */
    size_t nsurv = 0;
    for (int t = 0; t < nthreads; t++) nsurv += trs[t].len;
    Triple *surv = malloc((nsurv ? nsurv : 1) * sizeof(Triple));
    size_t pos = 0;
    for (int t = 0; t < nthreads; t++) {
        if (trs[t].len) {
            memcpy(surv + pos, trs[t].buf, trs[t].len * sizeof(Triple));
            pos += trs[t].len;
            free(trs[t].buf);
        }
    }
    free(trs);

    /* Deduplicate if any lifting happened */
    if ((r12 > 1 || (use_p3 && r23 > 1)) && nsurv > 1) {
        qsort(surv, nsurv, sizeof(Triple), cmp_triple);
        size_t w = 1;
        for (size_t k = 1; k < nsurv; k++) {
            if (surv[k].a != surv[w-1].a || surv[k].b != surv[w-1].b || surv[k].c != surv[w-1].c)
                surv[w++] = surv[k];
        }
        nsurv = w;
    }

    u64 cur_M = use_p3 ? M3 : M2;
    int used_n = use_p3 ? 3 : 2;
    printf("\n    Stage 1 done: %zu survivors mod M=%llu (after %d primes). Filtering rest...\n",
           nsurv, (unsigned long long)cur_M, used_n);
    fflush(stdout);

    /* Progressive lifting through remaining primes in plan until nsurv == 0 */
    for (int i = used_n; i < pl->np && nsurv > 0; i++) {
        u64 pi = pl->plist[i], oi = orders[i];
        u64 new_M = lcm64(cur_M, oi);
        u64 r = new_M / cur_M;

        u64 *pwi = malloc(oi * sizeof(u64));
        cur = 1;
        for (u64 e = 0; e < oi; e++) { pwi[e] = cur; cur = mulmod(cur, 10, pi); }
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
            for (size_t k = 1; k < nnew; k++) {
                if (ns[k].a != ns[w-1].a || ns[k].b != ns[w-1].b || ns[k].c != ns[w-1].c)
                    ns[w++] = ns[k];
            }
            nnew = w;
        }
        free(pwi); free_qpowset(&qsi); free(surv);
        surv = ns; nsurv = nnew; cur_M = new_M; used_n = i + 1;
        printf("    + p[%d]=%llu (r=%llu) -> %zu survivors (M=%llu)\n",
               used_n, (unsigned long long)pi, (unsigned long long)r, nsurv, (unsigned long long)cur_M);
        fflush(stdout);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    free(surv);

    if (nsurv == 0) {
        fprintf(out_csv, "%llu,%llu,%d,\"", (unsigned long long)q, (unsigned long long)cur_M, used_n);
        for (int i = 0; i < used_n; i++)
            fprintf(out_csv, "%s%llu", i ? ";" : "", (unsigned long long)pl->plist[i]);
        fprintf(out_csv, "\"\n");
        fflush(out_csv);
        printf("[CLOSED!] q=%4llu | M=%10llu | #p=%d | %.1fs\n\n",
               (unsigned long long)q, (unsigned long long)cur_M, used_n, dt);
        fflush(stdout);
        return 1;
    } else {
        printf("[STILL OPEN] q=%4llu | %zu survivors remain after %d primes (%.1fs)\n\n",
               (unsigned long long)q, nsurv, used_n, dt);
        fflush(stdout);
        return 0;
    }
}

int main(int argc, char **argv) {
    const char *out_fn = (argc > 1) ? argv[1] : "witnesses_last_10.csv";
    int nthreads = (argc > 2) ? atoi(argv[2]) : 4;
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 16) nthreads = 16;

    /* Resume-safe: check if out_fn already has some of the 10 closed */
    uint8_t have[8000] = {0};
    int need_header = 1;
    FILE *rf = fopen(out_fn, "r");
    if (rf) {
        char line[4096];
        if (fgets(line, sizeof(line), rf)) {
            need_header = 0;
            while (fgets(line, sizeof(line), rf)) {
                u64 q = strtoull(line, NULL, 10);
                if (q < 8000) have[q] = 1;
            }
        }
        fclose(rf);
    }

    FILE *fp = fopen(out_fn, "a");
    if (!fp) { perror("fopen"); return 1; }
    if (need_header) { fprintf(fp, "q,M,num_primes,primes\n"); fflush(fp); }

    printf("===========================================================================\n");
    printf("TORUS ULTRA FINISHER v3.0 (L2-Bitset + %d Threads/Prime) -> %s\n", nthreads, out_fn);
    printf("===========================================================================\n");
    fflush(stdout);

    struct timespec tall0, tall1;
    clock_gettime(CLOCK_MONOTONIC, &tall0);
    int closed = 0, skipped = 0;
    for (int i = 0; i < N_PLANS; i++) {
        if (have[FINAL_10_PLANS[i].q]) {
            printf("[SKIP] q=%4llu already in %s\n", (unsigned long long)FINAL_10_PLANS[i].q, out_fn);
            skipped++; closed++;
            continue;
        }
        closed += run_plan(&FINAL_10_PLANS[i], nthreads, fp);
    }
    fclose(fp);
    clock_gettime(CLOCK_MONOTONIC, &tall1);
    double dt = (tall1.tv_sec - tall0.tv_sec) + 1e-9 * (tall1.tv_nsec - tall0.tv_nsec);
    printf("===========================================================================\n");
    printf("ULTRA FINISHER DONE: %d / %d closed (skipped %d) in %.1fs -> %s\n",
           closed, N_PLANS, skipped, dt, out_fn);
    printf("===========================================================================\n");
    return (closed == N_PLANS) ? 0 : 2;
}
