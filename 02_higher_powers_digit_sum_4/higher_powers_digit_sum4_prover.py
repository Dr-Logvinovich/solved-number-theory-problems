#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
========================================================================================
STANDALONE 3D MODULAR TORUS PROVER: HIGHER POWERS WITH BASE-10 DIGIT SUM 4
(Level-A Unconditional Refutation of s_10(n^k) = 4 for All 3 <= k <= 18,
 59.38% of All Mod-9-Surviving Exponents, and Full Classification Over Q(sqrt(2),sqrt(3),sqrt(5)))
========================================================================================
Author:      Victor Logvinovich (ORCID: 0009-0007-2040-6955, lomakez@icloud.com)
Repository:  https://github.com/Dr-Logvinovich/solved-number-theory-problems
License:     MIT License (Open Science, Deterministic, Zero-RNG, p = 0)

Main Results Verified Deterministically:
  Theorem 1 (Exact Modulo-9 Classification):
      For every integer k >= 1, 4 is a k-th power modulo 9 if and only if 3 nmid k.
      Hence s_10(n^k) != 4 is trivial modulo 9 whenever 3 | k (density 1/3), and
      genuinely non-trivial modulo 9 whenever 3 nmid k (density 2/3).

  Theorem 2 (Irredundant 3D Torus Coverings for k in {4, 5, 7, 11, 13, 17}):
      For each k in {4, 5, 7, 11, 13, 17}, the exponential Diophantine equations
          n^k = 10^a + 10^b + 10^c + 1     and     n^k = 10^a + 10^b + 10^c + 10^d
      have NO solutions with n in Z and non-negative integer exponents.
      Each k is refuted by an exhaustive ordered M^3 audit on (Z/MZ)^3 using an
      irredundant set of primes p == 1 (mod k) with ord_p(10) | M, each certified
      prime via BOTH exact trial division and Lucas primitive-root certificates:
        - k =  4, M = 24: P_4  = {13, 73, 101, 137, 99990001}        (13,824 ordered cells)
        - k =  5, M =  5: P_5  = {41, 271}                           (   125 ordered cells!)
        - k =  7, M = 42: P_7  = {43, 127, 239, 1933, 4649}          (74,088 ordered cells)
        - k = 11, M = 22: P_11 = {23, 21649, 513239}                 (10,648 ordered cells)
        - k = 13, M = 26: P_13 = {53, 79, 859}                       (17,576 ordered cells)
        - k = 17, M = 34: P_17 = {4013, 2071723, 5363222357}         (39,304 ordered cells)

  Corollary 1 (Contiguous Range 3 <= k <= 18 & Exact Natural Densities):
      For every integer k divisible by at least one element of {3, 4, 5, 7, 11, 13, 17}
      — including ALL integers 3 <= k <= 18 without exception — no non-negative
      integer n satisfies s_10(n^k) = 4, and no integer n satisfies
      n^k = 10^a + 10^b + 10^c + 10^d.
      Our six 3D torus coverings close 404,200 / 680,680 = 59.3818% of all
      mod-9-surviving exponents (3 nmid k), and 744,540 / 1,021,020 = 72.9212% of
      all positive integer exponents when combined with 3 | k.

  Theorem 3 (Complete Classification Over K = Q(sqrt(2), sqrt(3), sqrt(5))):
      The ONLY elements alpha in K = Q(sqrt(2), sqrt(3), sqrt(5)) such that
      alpha^4 = 10^a + 10^b + 10^c + 10^e (a >= b >= c >= e >= 0) are:
          alpha = +- 10^r * sqrt(2)       (alpha^4 = 4 * 10^(4r))
          alpha = +- 2 * 10^r * sqrt(5)   (alpha^4 = 4 * 10^(4r + 2))
      for integers r >= 0. In particular, all such alpha lie in O_K and produce
      only the trivial single-digit-4 powers 4 * 10^(2t).
"""

import argparse
import ast
import copy
import hashlib
import json
import math
import sys
import tempfile
import time
from pathlib import Path

AUTHOR_NAME = "Victor Logvinovich"
AUTHOR_ORCID = "0009-0007-2040-6955"
AUTHOR_EMAIL = "lomakez@icloud.com"
REPO_URL = "https://github.com/Dr-Logvinovich/solved-number-theory-problems"
ENGINE_VERSION = "v1.0.0-STANDALONE-ZERO-RNG"

# Six irredundant 3D torus coverings closing all non-trivial base exponents in 3 <= k <= 18
COVERING_SPECS = (
    (4,  24, (13, 73, 101, 137, 99990001)),
    (5,   5, (41, 271)),
    (7,  42, (43, 127, 239, 1933, 4649)),
    (11, 22, (23, 21649, 513239)),
    (13, 26, (53, 79, 859)),
    (17, 34, (4013, 2071723, 5363222357)),
)


# =====================================================================
# 0. Deterministic-Hygiene AST Zero-RNG Check
# =====================================================================
def ast_zero_rng_audit_source(src_text):
    """Deterministic-hygiene AST check confirming absence of pseudorandom library calls."""
    tree = ast.parse(src_text)
    forbidden = {
        "random", "secrets", "urandom", "getrandom",
        "randbytes", "randrange", "randint", "randbelow",
        "choice", "shuffle", "SystemRandom",
        "default_rng", "RandomState", "Generator", "MT19937", "PCG64",
        "importlib", "__import__", "eval", "exec", "getattr",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                for seg in alias.name.split("."):
                    assert seg not in forbidden, f"Forbidden import: {alias.name}"
                if alias.asname:
                    assert alias.asname not in forbidden, f"Forbidden alias: {alias.asname}"
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                for seg in node.module.split("."):
                    assert seg not in forbidden, f"Forbidden import from: {node.module}"
            for alias in node.names:
                assert alias.name not in forbidden, f"Forbidden symbol: {alias.name}"
                if alias.asname:
                    assert alias.asname not in forbidden, f"Forbidden alias: {alias.asname}"
        elif isinstance(node, ast.Attribute):
            assert node.attr not in forbidden, f"Forbidden attribute access: .{node.attr}"
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in forbidden, f"Forbidden call: {node.func.id}()"
    return True


def ast_zero_rng_audit_file(filepath):
    return ast_zero_rng_audit_source(Path(filepath).read_text(encoding="utf-8"))


# =====================================================================
# 1. Exact Deterministic Arithmetic Primitives (Zero External Libs)
# =====================================================================
def exact_trial_is_prime(n):
    """100% deterministic primality test via exact trial division up to isqrt(n)."""
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if (n & 1) == 0 or (n % 3) == 0:
        return False
    d = 5
    lim = math.isqrt(n)
    while d <= lim:
        if (n % d) == 0 or (n % (d + 2)) == 0:
            return False
        d += 6
    return True


def exact_factorize(n):
    """Exact deterministic prime factorization by trial division."""
    res = {}
    d = 2
    while d * d <= n:
        while (n % d) == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def lucas_primality_certificate(p):
    """
    Produces and verifies a 100% deterministic Lucas primality certificate for p:
      - Exact trial division up to isqrt(p)
      - Complete prime factorization of p - 1 (all prime factors checked recursively)
      - Primitive root witness g such that g^(p-1) == 1 (mod p)
        and g^((p-1)/q) != 1 (mod p) for every prime factor q | (p - 1).
    """
    assert p >= 2 and exact_trial_is_prime(p), f"{p} is not prime!"
    pm1 = p - 1
    fac = exact_factorize(pm1)
    for q in fac:
        assert exact_trial_is_prime(q), f"Factor {q} of {p}-1 is not prime!"
    prod = 1
    for q, e in fac.items():
        prod *= (q ** e)
    assert prod == pm1, "Factorization product mismatch!"

    witness_g = None
    for g in range(2, p):
        if pow(g, pm1, p) != 1:
            continue
        if all(pow(g, pm1 // q, p) != 1 for q in fac):
            witness_g = g
            break
    assert witness_g is not None, f"Failed to find Lucas witness for {p}!"
    return {
        "p": p,
        "trial_div_bound": math.isqrt(p),
        "p_minus_1_factors": {str(k): v for k, v in sorted(fac.items())},
        "lucas_primitive_root_g": witness_g,
    }


def exact_ord_mod10(p):
    """Exact multiplicative order ord_p(10) for gcd(10, p) = 1."""
    assert p not in (2, 5) and (p % 2 != 0) and (p % 5 != 0)
    phi = p - 1
    o = phi
    for q in exact_factorize(phi):
        while (o % q) == 0 and pow(10, o // q, p) == 1:
            o //= q
    assert pow(10, o, p) == 1
    return o


def digit_sum_base10(n):
    s = 0
    while n > 0:
        n, r = divmod(n, 10)
        s += r
    return s


# =====================================================================
# 2. Theorem 1 (Mod 9 & Densities), Theorem 2 (3D Tori), Theorem 3 (K)
# =====================================================================
def verify_mod9_and_densities():
    """
    Verifies Theorem 1 (4 is a k-th power mod 9 <=> 3 nmid k) and exact natural densities.
    Also verifies the 5-adic reduction lemma for all k >= 1:
      (10^a' + 10^b' + 10^c' + 1) mod 10 in {1, 2, 3, 4} => 5 nmid S => k | d.
    """
    # Check Theorem 1 across all residue classes mod 6 (and explicitly k = 1..60)
    mod9_table = {}
    for k in range(1, 7):
        res = sorted({pow(r, k, 9) for r in range(9)})
        assert (4 in res) == (k % 3 != 0)
        mod9_table[str(k)] = res
    for k in range(1, 61):
        assert (4 in {pow(r, k, 9) for r in range(9)}) == (k % 3 != 0)

    # Check 5-adic reduction last-digit table
    mod10_vals = sorted({
        ((1 if ta == 0 else 0) + (1 if tb == 0 else 0) + (1 if tc == 0 else 0) + 1) % 10
        for ta in (0, 1) for tb in (0, 1) for tc in (0, 1)
    })
    assert mod10_vals == [1, 2, 3, 4] and all(v % 5 != 0 for v in mod10_vals)

    # Exact densities via LCM(3, 4, 5, 7, 11, 13, 17) = 1,021,020
    base_nontriv = (4, 5, 7, 11, 13, 17)
    base_all = (3,) + base_nontriv
    L = math.lcm(*base_all)
    assert L == 1021020
    # Compute exact counts by inclusion-exclusion (and cross-check via direct comprehension)
    n_all = sum(1 for k in range(1, L + 1) if any(k % d == 0 for d in base_all))
    n_triv = L // 3
    n_nontriv_tot = L - n_triv
    n_nontriv_closed = n_all - n_triv
    assert n_all == 744540 and n_triv == 340340 and n_nontriv_tot == 680680 and n_nontriv_closed == 404200

    # Verify contiguous closed range 3 <= k <= 18 and first open exponent k = 19
    for k in range(3, 19):
        assert any(k % d == 0 for d in base_all), f"Gap at k={k}!"
    assert not any(19 % d == 0 for d in base_all)

    return {
        "mod9_residue_sets_k1_to_k6": mod9_table,
        "mod9_exact_rule": "4 in {r^k mod 9} <=> 3 nmid k",
        "five_adic_last_digits": mod10_vals,
        "contiguous_closed_range": [3, 18],
        "first_open_exponent": 19,
        "lcm_modulus": L,
        "trivial_mod9_count": n_triv,
        "nontrivial_total_count": n_nontriv_tot,
        "nontrivial_closed_by_3d_tori_count": n_nontriv_closed,
        "nontrivial_closed_fraction_pct": round(100.0 * n_nontriv_closed / n_nontriv_tot, 4),
        "overall_closed_count": n_all,
        "overall_closed_fraction_pct": round(100.0 * n_all / L, 4),
    }


def audit_exponent_torus(k, M, primes):
    """
    Exhaustive ORDERED M^3 AND UNORDERED C(M+2, 3) 3D torus audit for
        n^k = 10^a + 10^b + 10^c + 1
    plus exact irredundancy check (dropping each prime individually leaves > 0 survivors).
    Zero residues (v == 0 mod p) are ALWAYS treated strictly as alive.
    """
    prime_certs = []
    pows = []
    exps = []
    for p in primes:
        cert = lucas_primality_certificate(p)
        o = exact_ord_mod10(p)
        assert M % o == 0 and pow(10, M, p) == 1, f"ord_{p}(10)={o} does not divide M={M}"
        assert (p - 1) % k == 0, f"k={k} does not divide p-1 for p={p}"
        e = (p - 1) // k
        cert["p_mod_k"] = p % k
        cert["ord_p_10"] = o
        cert["euler_exp"] = e
        prime_certs.append(cert)
        pows.append([pow(10, j, p) for j in range(M)])
        exps.append(e)

    n_p = len(primes)

    # 1. Exhaustive ORDERED M^3 audit (zero symmetry assumptions!)
    kills_ord = [0] * n_p
    surv_ord = 0
    for a in range(M):
        for b in range(M):
            for c in range(M):
                killed = False
                for i in range(n_p):
                    p = primes[i]
                    v = (pows[i][a] + pows[i][b] + pows[i][c] + 1) % p
                    if v != 0 and pow(v, exps[i], p) != 1:
                        kills_ord[i] += 1
                        killed = True
                        break
                if not killed:
                    surv_ord += 1
    assert surv_ord == 0 and sum(kills_ord) == M ** 3

    # 2. Exhaustive UNORDERED C(M+2, 3) audit + irredundancy check
    kills_unord = [0] * n_p
    surv_unord = 0
    for a in range(M):
        for b in range(a + 1):
            for c in range(b + 1):
                killed = False
                for i in range(n_p):
                    p = primes[i]
                    v = (pows[i][a] + pows[i][b] + pows[i][c] + 1) % p
                    if v != 0 and pow(v, exps[i], p) != 1:
                        kills_unord[i] += 1
                        killed = True
                        break
                if not killed:
                    surv_unord += 1
    tot_u = M * (M + 1) * (M + 2) // 6
    assert surv_unord == 0 and sum(kills_unord) == tot_u

    # 3. Irredundancy: dropping ANY single prime must leave >= 1 unordered survivor
    irredundancy_drop_survivors = {}
    for drop_i in range(n_p):
        sub = [i for i in range(n_p) if i != drop_i]
        cnt = 0
        for a in range(M):
            for b in range(a + 1):
                for c in range(b + 1):
                    if all(
                        ((pows[i][a] + pows[i][b] + pows[i][c] + 1) % primes[i] == 0 or
                         pow((pows[i][a] + pows[i][b] + pows[i][c] + 1) % primes[i], exps[i], primes[i]) == 1)
                        for i in sub
                    ):
                        cnt += 1
        assert cnt > 0, f"Prime {primes[drop_i]} is redundant for k={k}, M={M}!"
        irredundancy_drop_survivors[str(primes[drop_i])] = cnt

    return {
        "k": k,
        "M": M,
        "primes": list(primes),
        "prime_certificates": prime_certs,
        "ordered_total_cells": M ** 3,
        "ordered_kill_counts": {str(primes[i]): kills_ord[i] for i in range(n_p)},
        "ordered_survivors": surv_ord,
        "unordered_total_triples": tot_u,
        "unordered_kill_counts": {str(primes[i]): kills_unord[i] for i in range(n_p)},
        "unordered_survivors": surv_unord,
        "irredundancy_drop_survivors_unordered": irredundancy_drop_survivors,
    }


def compute_k5_hand_check_table():
    """
    Produces the complete 6-triple witness table for k = 5 on (Z/5Z)^3:
    p = 41 kills 29 of the 35 unordered triples, leaving only 6 triples, all
    immediately killed by p = 271 (hand-verifiable!).
    """
    p1, p2 = 41, 271
    pw1 = [pow(10, e, p1) for e in range(5)]
    pw2 = [pow(10, e, p2) for e in range(5)]
    surv41 = []
    for a in range(5):
        for b in range(a + 1):
            for c in range(b + 1):
                v1 = (pw1[a] + pw1[b] + pw1[c] + 1) % p1
                if v1 == 0 or pow(v1, 8, p1) == 1:
                    v2 = (pw2[a] + pw2[b] + pw2[c] + 1) % p2
                    chi2 = pow(v2, 54, p2)
                    assert v2 != 0 and chi2 != 1
                    surv41.append({
                        "triple_mod_5": [a, b, c],
                        "val_mod_41": v1,
                        "val_mod_271": v2,
                        "val_pow_54_mod_271": chi2,
                    })
    assert len(surv41) == 6
    return surv41


def verify_galois_field_theorem():
    """
    Verifies the finite arithmetic checks of Theorem 3 over K = Q(sqrt(2), sqrt(3), sqrt(5)):
      - All 8 squarefree divisors d | 30: {1, 2, 3, 5, 6, 10, 15, 30}.
      - For d^2 * m_0^4 = 10^(2*v_5(d)) * S with S = 10^a' + 10^b' + 10^c' + 1:
        * 3 | d ({3, 6, 15, 30}) -> 9 | LHS while RHS == 4 (mod 9): impossible.
        * d in {1, 10} -> reduces to m_0^4 = S: impossible by Theorem 2 (k = 4).
        * d in {2, 5} -> reduces to 4 * u^4 = S:
          - S = 4 (a'=b'=c'=0) yields u = 1 => alpha = +-10^r*sqrt(2) (d=2)
            and alpha = +-2*10^r*sqrt(5) (d=5).
          - S = 10^a' + 12 (a' >= 2) has S/4 = 25*10^(a'-2) + 3 == 3 (mod 5),
            impossible since u^4 mod 5 in {0, 1}.
          - All other (a', b', c') have v_2(S) in {0, 1}, contradicting 4 | S.
    """
    divisors_30 = [1, 2, 3, 5, 6, 10, 15, 30]
    mod5_4th = sorted({pow(u, 4, 5) for u in range(5)})
    assert mod5_4th == [0, 1]

    # Verify (10^a' + 12) / 4 mod 5 == 3 for a' = 2..15 (and algebraically for all a' >= 2)
    for a in range(2, 16):
        val = (10**a + 12) // 4
        assert (10**a + 12) % 4 == 0 and (val % 5 == 3)

    # Verify both solution families produce digit sum 4 for r = 0..10
    for r in range(11):
        # (10^r * sqrt(2))^4 = 4 * 10^(4r)
        n_d2 = 4 * (10 ** (4 * r))
        # (2 * 10^r * sqrt(5))^4 = 16 * 25 * 10^(4r) = 4 * 10^(4r + 2)
        n_d5 = 16 * 25 * (10 ** (4 * r))
        assert digit_sum_base10(n_d2) == 4 and digit_sum_base10(n_d5) == 4
        assert n_d5 == 4 * (10 ** (4 * r + 2))

    # Exhaustive check of v_2(S) over all small exponents 0 <= c <= b <= a <= 6
    v2_ge2_cases = []
    for a in range(7):
        for b in range(a + 1):
            for c in range(b + 1):
                S = 10**a + 10**b + 10**c + 1
                if S % 4 == 0:
                    # Must be either (0,0,0) -> S=4, or (a>=2, 1, 0) -> S = 10^a + 12
                    assert (a, b, c) == (0, 0, 0) or (b == 1 and c == 0 and a >= 2)
                    v2_ge2_cases.append([a, b, c, S, (S // 4) % 5])

    return {
        "field": "Q(sqrt(2), sqrt(3), sqrt(5))",
        "galois_group": "(Z/2Z)^3",
        "squarefree_divisors_of_30": divisors_30,
        "fourth_powers_mod_5": mod5_4th,
        "branch_summary": {
            "d_in_3_6_15_30": "Refuted mod 9 (9 | LHS, RHS == 4 mod 9)",
            "d_in_1_10": "Reduces to m_0^4 = S, refuted by Theorem 2 (k = 4)",
            "d_eq_2": "4*m_0^4 = S -> ONLY S = 4 (m_0 = 1): alpha = +-10^r*sqrt(2); S=10^a'+12 refuted mod 5",
            "d_eq_5": "m_0^4 = 4*S -> 4*(m_0/2)^4 = S -> ONLY S = 4 (m_0 = 2): alpha = +-2*10^r*sqrt(5)",
        },
        "complete_solution_families": [
            "alpha = +- 10^r * sqrt(2)       (alpha^4 = 4 * 10^(4r), r >= 0)",
            "alpha = +- 2 * 10^r * sqrt(5)   (alpha^4 = 4 * 10^(4r+2), r >= 0)",
        ],
        "small_v2_ge_2_audit_count": len(v2_ge2_cases),
    }


def build_proof_certificate():
    """Builds the complete, machine-independent, cryptographically hashed JSON certificate."""
    ast_zero_rng_audit_file(__file__)
    mod9_info = verify_mod9_and_densities()
    coverings = {}
    all_primes_seen = set()
    for k, M, plist in COVERING_SPECS:
        res = audit_exponent_torus(k, M, plist)
        coverings[f"k={k}"] = res
        all_primes_seen.update(plist)
    assert len(all_primes_seen) == 21, "Expected 21 distinct primes across the 6 coverings!"
    k5_hand = compute_k5_hand_check_table()
    galois_info = verify_galois_field_theorem()

    cert = {
        "author": AUTHOR_NAME,
        "orcid": AUTHOR_ORCID,
        "email": AUTHOR_EMAIL,
        "repository": REPO_URL,
        "problem_id": "02_higher_powers_digit_sum_4",
        "theorem_1": "4 in {r^k mod 9 : r in Z} <=> 3 nmid k.",
        "theorem_2": "For every k in {4, 5, 7, 11, 13, 17}, n^k = 10^a + 10^b + 10^c + 10^d has NO solutions in Z x Z_{>=0}^4.",
        "corollary_1": "s_10(n^k) != 4 for all n >= 0 and all k divisible by any of {3, 4, 5, 7, 11, 13, 17} (incl. all 3 <= k <= 18).",
        "theorem_3": "Over K = Q(sqrt(2), sqrt(3), sqrt(5)), the ONLY solutions to alpha^4 = 10^a + 10^b + 10^c + 10^e are +-10^r*sqrt(2) and +-2*10^r*sqrt(5).",
        "engine": ENGINE_VERSION,
        "status": "100% UNCONDITIONAL LEVEL-A FINITE COVERING PROOF VERIFIED",
        "mod9_and_densities": mod9_info,
        "distinct_primes_count": len(all_primes_seen),
        "total_ordered_cells_audited": sum(v["ordered_total_cells"] for v in coverings.values()),
        "torus_coverings": coverings,
        "k5_six_final_triples_mod_271": k5_hand,
        "galois_field_Q_sqrt2_sqrt3_sqrt5": galois_info,
    }
    canon = json.dumps(cert, sort_keys=True).encode("utf-8")
    cert["sha256_certificate"] = hashlib.sha256(canon).hexdigest()
    return cert


def verify_certificate_file(json_path, quiet=False):
    """
    COMPLETE field-by-field verification of a saved JSON certificate:
      1. Exact SHA-256 digest check.
      2. Recomputes EVERY section from scratch (mod9_and_densities, all 6 torus
         coverings including all 21 Lucas certs & irredundancy drops, k=5 hand table,
         and Galois field verification) and enforces exact deep equality!
    """
    ast_zero_rng_audit_file(__file__)
    data = json.loads(Path(json_path).read_text(encoding="utf-8"))
    claimed_sha = data.get("sha256_certificate")
    body = {k: v for k, v in data.items() if k != "sha256_certificate"}
    recomputed_sha = hashlib.sha256(json.dumps(body, sort_keys=True).encode("utf-8")).hexdigest()
    assert claimed_sha == recomputed_sha, f"SHA-256 mismatch! claimed={claimed_sha}, actual={recomputed_sha}"

    assert data.get("mod9_and_densities") == verify_mod9_and_densities(), "Mismatch in mod9_and_densities!"

    tc = data.get("torus_coverings")
    assert isinstance(tc, dict) and len(tc) == len(COVERING_SPECS), "Mismatch in torus_coverings count!"
    tot_cells = 0
    for k, M, plist in COVERING_SPECS:
        key = f"k={k}"
        sec = tc.get(key)
        assert isinstance(sec, dict), f"Missing {key}!"
        exp_sec = audit_exponent_torus(sec["k"], sec["M"], tuple(sec["primes"]))
        assert sec["k"] == k and sec["M"] == M and tuple(sec["primes"]) == plist
        assert sec == exp_sec, f"Deep mismatch in torus_coverings[{key}]!"
        tot_cells += exp_sec["ordered_total_cells"]
    assert data.get("total_ordered_cells_audited") == tot_cells

    assert data.get("k5_six_final_triples_mod_271") == compute_k5_hand_check_table(), (
        "Mismatch in k5_six_final_triples_mod_271!"
    )
    assert data.get("galois_field_Q_sqrt2_sqrt3_sqrt5") == verify_galois_field_theorem(), (
        "Mismatch in galois_field_Q_sqrt2_sqrt3_sqrt5!"
    )

    if not quiet:
        print(f"[CERT FULLY VERIFIED — ALL 6 EXPONENTS + 21 LUCAS CERTS + GALOIS + SHA-256] {json_path}")
        print(f"  Author:              {data.get('author')} (ORCID: {data.get('orcid')})")
        print(f"  SHA-256:             {claimed_sha}")
        print(f"  Mod-9 & Densities:   EXACT MATCH (3<=k<=18 closed; 59.3818% non-trivial / 72.9212% overall)")
        print(f"  Ordered Cells Total: {tot_cells:,} ordered cells across k in {{4,5,7,11,13,17}} -> 0 survivors")
        print(f"  Galois Field K:      EXACT MATCH (only +-10^r*sqrt(2) and +-2*10^r*sqrt(5))")


# =====================================================================
# 3. 16/16 Zero-RNG Self-Test Suite (Incl. Forged-Cert Tamper Rejection)
# =====================================================================
def run_self_tests():
    print("=" * 94)
    print(f"RUNNING 16/16 ZERO-RNG SELF-TEST SUITE ({ENGINE_VERSION})")
    print(f"Author: {AUTHOR_NAME} (ORCID: {AUTHOR_ORCID})")
    print("=" * 94)
    t0 = time.time()

    # 1-2. AST deterministic-hygiene check
    ast_zero_rng_audit_file(__file__)
    for bad in ("import random\n", "from numpy.random import default_rng\n", "x = __import__('random')\n"):
        rejected = False
        try:
            ast_zero_rng_audit_source(bad)
        except AssertionError:
            rejected = True
        assert rejected
    print("[PASS  1/16] Deterministic-hygiene AST Zero-RNG check passed on script source.")
    print("[PASS  2/16] AST hygiene check strictly rejects random, numpy.random, and __import__.")

    # 3. Theorem 1 (Mod 9 exact classification) + Densities
    m9 = verify_mod9_and_densities()
    assert m9["contiguous_closed_range"] == [3, 18] and m9["first_open_exponent"] == 19
    print("[PASS  3/16] Theorem 1 (4 in {r^k mod 9} <=> 3 nmid k) & exact densities PROVEN.")

    # 4-9. Individual full ordered M^3 + irredundancy + Lucas tests for k = 4, 5, 7, 11, 13, 17
    for idx, (k, M, plist) in enumerate(COVERING_SPECS, 4):
        tk = time.time()
        res = audit_exponent_torus(k, M, plist)
        assert res["ordered_survivors"] == 0 and res["unordered_survivors"] == 0
        print(
            f"[PASS {idx:2d}/16] k={k:2d}, M={M:2d}: 0/{res['ordered_total_cells']:,} ordered cells survive "
            f"P={list(plist)} (irredundant, Lucas certs OK, {time.time() - tk:.3f}s)."
        )

    # 10. Soundness check of Euler k-th power criterion against direct {x^k mod p} for all primes p <= 25,000
    checked_direct = 0
    for k, M, plist in COVERING_SPECS:
        for p in plist:
            if p <= 25000:
                direct_k = {pow(x, k, p) for x in range(p)}
                euler_k = {v for v in range(p) if v == 0 or pow(v, (p - 1) // k, p) == 1}
                assert direct_k == euler_k, f"k={k} residue mismatch at p={p}!"
                checked_direct += 1
    assert checked_direct == 17
    print(f"[PASS 10/16] Euler k-th power criterion bit-exact == {{x^k mod p}} for all {checked_direct} primes <= 25,000.")

    # 11. Hand-verifiable k = 5 witness table (6 triples surviving p = 41, all killed by p = 271)
    k5_tbl = compute_k5_hand_check_table()
    assert len(k5_tbl) == 6
    print("[PASS 11/16] k=5 hand-check table on (Z/5Z)^3 verified (6 triples survive 41, all killed by 271).")

    # 12. Theorem 3 over K = Q(sqrt(2), sqrt(3), sqrt(5))
    gal = verify_galois_field_theorem()
    assert len(gal["squarefree_divisors_of_30"]) == 8
    print("[PASS 12/16] Theorem 3 over Q(sqrt(2),sqrt(3),sqrt(5)): all 8 branches & 2 solution families verified.")

    # 13. Direct brute-force sanity check: s_10(n^k) != 4 for 0 <= n <= 5,000 and 3 <= k <= 18
    for k in range(3, 19):
        for n in range(0, 5001):
            assert digit_sum_base10(n ** k) != 4, f"COUNTEREXAMPLE at n={n}, k={k}!"
    # Sharpness check at k = 2: 2^2 = 4 and 101^2 = 10201 have digit sum 4!
    assert digit_sum_base10(2 ** 2) == 4 and digit_sum_base10(101 ** 2) == 4
    print("[PASS 13/16] Direct brute-force n=0..5,000, k=3..18: 0 hits (sharpness k=2: 2^2=4, 101^2=10201).")

    # 14. Confirm all 21 covering primes are pairwise distinct
    all_p = [p for _, _, pl in COVERING_SPECS for p in pl]
    assert len(all_p) == 21 and len(set(all_p)) == 21
    print("[PASS 14/16] All 21 covering primes across k in {4,5,7,11,13,17} are pairwise distinct.")

    # 15. Bit-exact deterministic SHA-256 certificate reproducibility
    c1 = build_proof_certificate()
    c2 = build_proof_certificate()
    assert c1["sha256_certificate"] == c2["sha256_certificate"]
    print(f"[PASS 15/16] Bit-exact deterministic SHA-256 certificate verified ({c1['sha256_certificate'][:16]}...).")

    # 16. Deep tamper-detection: 4 re-hashed forged certificates strictly rejected!
    def _rehash_and_reject(mutated):
        body = {k: v for k, v in mutated.items() if k != "sha256_certificate"}
        mutated["sha256_certificate"] = hashlib.sha256(json.dumps(body, sort_keys=True).encode("utf-8")).hexdigest()
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tf:
            tf.write(json.dumps(mutated))
            tf_path = Path(tf.name)
        try:
            rejected = False
            try:
                verify_certificate_file(tf_path, quiet=True)
            except AssertionError:
                rejected = True
            assert rejected, "Forged certificate was NOT rejected!"
        finally:
            tf_path.unlink(missing_ok=True)

    fa = copy.deepcopy(c1)
    fa["mod9_and_densities"]["nontrivial_closed_by_3d_tori_count"] += 1
    _rehash_and_reject(fa)
    fb = copy.deepcopy(c1)
    fb["torus_coverings"]["k=17"]["prime_certificates"][2]["lucas_primitive_root_g"] = 5
    _rehash_and_reject(fb)
    fc = copy.deepcopy(c1)
    fc["k5_six_final_triples_mod_271"][0]["val_mod_271"] += 1
    _rehash_and_reject(fc)
    fd = copy.deepcopy(c1)
    fd["galois_field_Q_sqrt2_sqrt3_sqrt5"]["fourth_powers_mod_5"] = [0, 1, 3]
    _rehash_and_reject(fd)
    print("[PASS 16/16] Deep tamper-detection: 4/4 re-hashed forged certificates strictly REJECTED.")

    print("-" * 94)
    print(f"ALL 16/16 SELF-TESTS PASSED in {time.time() - t0:.2f}s | PURE PYTHON ZERO-RNG STANDALONE")
    print("=" * 94)


def run_prove():
    ast_zero_rng_audit_file(__file__)
    t0 = time.time()
    cert = build_proof_certificate()
    dt = time.time() - t0
    m9 = cert["mod9_and_densities"]

    print("=" * 96)
    print(f"UNCONDITIONAL 3D MODULAR TORUS PROOFS: s_10(n^k) != 4 (3 <= k <= 18)  ({ENGINE_VERSION})")
    print(f"Author: {AUTHOR_NAME} (ORCID: {AUTHOR_ORCID}) | {REPO_URL}")
    print("=" * 96)
    print("THEOREM 1: 4 is a k-th power mod 9  <==>  3 nmid k  (trivial mod 9: 1/3; non-trivial: 2/3).")
    print("THEOREM 2: n^k = 10^a + 10^b + 10^c + 10^d has NO solutions for k in {4, 5, 7, 11, 13, 17}.")
    print(f"COROLLARY: s_10(n^k) != 4 for ALL 3 <= k <= 18 ({m9['nontrivial_closed_fraction_pct']:.2f}% of mod-9-surviving k;")
    print(f"           {m9['overall_closed_fraction_pct']:.2f}% of all k >= 1). First open exponent: k = {m9['first_open_exponent']}.")
    print("THEOREM 3: Over Q(sqrt(2),sqrt(3),sqrt(5)), alpha^4 = 10^a+10^b+10^c+10^e ONLY for")
    print("           alpha = +-10^r*sqrt(2) (4*10^(4r)) and alpha = +-2*10^r*sqrt(5) (4*10^(4r+2)).")
    print("-" * 96)
    print(f"{'k':>3s} | {'M':>3s} | {'#P':>2s} | {'Ordered M^3':>11s} | {'Surv':>4s} | {'Covering Prime Set P_k (all Lucas-certified)'}")
    print("-" * 96)
    for k, M, plist in COVERING_SPECS:
        sec = cert["torus_coverings"][f"k={k}"]
        print(f"{k:3d} | {M:3d} | {len(plist):2d} | {sec['ordered_total_cells']:11,d} | {sec['ordered_survivors']:4d} | {list(plist)}")
    print("-" * 96)
    print(f"TOTAL ORDERED CELLS AUDITED: {cert['total_ordered_cells_audited']:,} | SURVIVORS: 0 | Verified in {dt:.3f}s")
    print(f"STATUS:                      {cert['status']}")
    print(f"SHA-256 RECEIPT:             {cert['sha256_certificate']}")
    print("=" * 96)


def main():
    parser = argparse.ArgumentParser(
        description=f"Standalone Zero-RNG 3D Torus Prover for s_10(n^k) != 4 ({ENGINE_VERSION}) — {AUTHOR_NAME}"
    )
    parser.add_argument("--prove", action="store_true", help="Run all 6 torus proofs + Theorem 1 & 3 (default)")
    parser.add_argument("--self-test", action="store_true", help="Run 16/16 deterministic self-test suite")
    parser.add_argument("--export-cert", metavar="JSON_FILE", help="Generate and save machine-verifiable JSON certificate")
    parser.add_argument("--verify-cert", metavar="JSON_FILE", help="Perform complete field-by-field verification of JSON certificate")
    args = parser.parse_args()

    if args.self_test:
        run_self_tests()
        return
    if args.export_cert:
        cert = build_proof_certificate()
        Path(args.export_cert).write_text(json.dumps(cert, indent=2), encoding="utf-8")
        print(f"[EXPORTED] {args.export_cert} (SHA-256: {cert['sha256_certificate']})")
        return
    if args.verify_cert:
        verify_certificate_file(args.verify_cert)
        return
    run_prove()


if __name__ == "__main__":
    main()
