# Solved Number Theory Problems

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](./LICENSE)
[![Python 3 Stdlib](https://img.shields.io/badge/Python-3.8%2B%20(Zero%20Deps)-3776AB.svg)](https://www.python.org/)
[![Verification: Zero-RNG](https://img.shields.io/badge/Verification-Deterministic%20%7C%20Zero--RNG-006666.svg)](#verification-standards)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--2040--6955-A6CE39.svg)](https://orcid.org/0009-0007-2040-6955)

**Author:** Victor Logvinovich ([ORCID: 0009-0007-2040-6955](https://orcid.org/0009-0007-2040-6955) · `lomakez@icloud.com`)  
**Repository:** Open-science archive of **Level-A unconditional, finite, machine-verified proofs** in elementary and algebraic number theory.

Every problem in this repository is resolved by reducing an infinite Diophantine or arithmetic question to an exact finite obstruction on a modular torus $(\mathbb{Z}/M\mathbb{Z})^d$, paired with deterministic primality certificates (exact trial division + Lucas primitive-root witnesses), a publication-ready LaTeX/PDF manuscript, a tamper-tested SHA-256 JSON certificate, and **two zero-dependency Python 3 codebases sharing zero code** (a primary prover and a clean-room auditor).

---

## Registry of Verified Problems

| # | Problem & Main Result | Torus / Algebraic Method | Preprint | Artifacts & SHA-256 |
|:-:|:---|:---|:---|:---|
| **01** | **No fourth power has decimal digit sum 4**<br>$n^4 \neq 10^a + 10^b + 10^c + 10^d$ ($n \in \mathbb{Z}$) and $s_{10}(n^4) \neq 4$ | Unique minimal 5-prime cover on $(\mathbb{Z}/24\mathbb{Z})^3$ (13,824 ordered cells) + secondary 9-prime cover on $(\mathbb{Z}/72\mathbb{Z})^3$ (all $p < 10^5$) | **Level-A (v1.0.2)**<br>[DOI: 10.13140/RG.2.2.15610.73922](https://doi.org/10.13140/RG.2.2.15610.73922) | [`01_fourth_power_digit_sum_4/`](./01_fourth_power_digit_sum_4/)<br>`bcbbe7cbc6b6f8ae...` |
| **02** | **Higher powers with decimal digit sum 4**<br>$s_{10}(n^k) \neq 4$ for all $3 \le k \le 18$ (59.38% of mod-9-surviving $k$, 72.92% overall) + full classification of $\alpha^4$ over $\mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5})$ | Exact mod-9 dichotomy ($3 \nmid k$) + 6 irredundant 3D torus covers for $k \in \lbrace 4, 5, 7, 11, 13, 17 \rbrace$ (21 Lucas-certified primes, 155,565 ordered cells) + Galois descent | **Level-A (v1.0.0)**<br>[ResearchGate Preprint](https://www.researchgate.net/publication/420012982_Unconditional_Refutation_of_Base-10_Digit_Sum_4_for_Higher_Powers_Irredundant_3D_Torus_Coverings_for_All_3_k_18_and_Complete_Galois_Classification_Over_Q2_3_5) | [`02_higher_powers_digit_sum_4/`](./02_higher_powers_digit_sum_4/)<br>`7243aabe80784994...` |

---

## Independent Verification in ~5 Seconds

No external libraries (`pip` packages) are required. Clone the repository and run both the primary provers and the zero-shared-code clean-room auditors:

```bash
git clone https://github.com/Dr-Logvinovich/solved-number-theory-problems.git
cd solved-number-theory-problems

# Problem 01: s_10(n^4) != 4  (15/15 self-tests + 7/7 clean-room audit)
python3 01_fourth_power_digit_sum_4/fourth_power_digit_sum4_prover.py --self-test
python3 01_fourth_power_digit_sum_4/fourth_power_digit_sum4_prover.py --verify-cert 01_fourth_power_digit_sum_4/proof_certificate_M24_P5.json
python3 01_fourth_power_digit_sum_4/independent_auditor.py 01_fourth_power_digit_sum_4/proof_certificate_M24_P5.json

# Problem 02: s_10(n^k) != 4 (3 <= k <= 18) & Q(sqrt(2), sqrt(3), sqrt(5))  (16/16 self-tests + 6/6 clean-room audit)
python3 02_higher_powers_digit_sum_4/higher_powers_digit_sum4_prover.py --self-test
python3 02_higher_powers_digit_sum_4/higher_powers_digit_sum4_prover.py --verify-cert 02_higher_powers_digit_sum_4/proof_certificate_higher_powers_s4.json
python3 02_higher_powers_digit_sum_4/independent_auditor.py 02_higher_powers_digit_sum_4/proof_certificate_higher_powers_s4.json
```

---

## Repository Layout

```text
solved-number-theory-problems/
├── LICENSE
├── README.md
├── 01_fourth_power_digit_sum_4/
│   ├── README.md
│   ├── fourth_power_digit_sum4_proof.pdf          # 7-page manuscript (pdflatex, 0 warnings)
│   ├── fourth_power_digit_sum4_proof.tex          # LaTeX source
│   ├── fourth_power_digit_sum4_prover.py          # Primary prover v1.0.2 (15/15 self-tests)
│   ├── independent_auditor.py                     # Clean-room auditor (zero shared code)
│   └── proof_certificate_M24_P5.json              # Deterministic SHA-256 certificate
└── 02_higher_powers_digit_sum_4/
    ├── README.md
    ├── higher_powers_digit_sum4_proof.pdf         # 7-page manuscript (pdflatex, 0 warnings)
    ├── higher_powers_digit_sum4_proof.tex         # LaTeX source
    ├── higher_powers_digit_sum4_prover.py         # Primary prover v1.0.0 (16/16 self-tests)
    ├── independent_auditor.py                     # Clean-room auditor (zero shared code)
    └── proof_certificate_higher_powers_s4.json    # Deterministic SHA-256 certificate
```

---

## Verification Standards & Epistemic Policy

1. **Exact Finite Arithmetic Only:** Zero probabilistic primality tests (no Miller–Rabin shortcuts), zero heuristics, zero floating-point approximations, and zero random number generators. Every covering prime is certified deterministically by both exact trial division up to $\lfloor \sqrt{p} \rfloor$ and a complete Lucas primitive-root certificate.
2. **Strict Treatment of Zero Residues:** Whenever an algebraic expression vanishes modulo $p$, the cell is treated strictly as *alive* (since $0 = 0^k \pmod p$) and is never discarded.
3. **Dual-Codebase Clean-Room Audits:** Every problem ships with a separate, minimal `independent_auditor.py` sharing zero code or imports with the primary prover, cross-checking explicit power-residue sets $\lbrace x^k \bmod p \rbrace$, step-by-step multiplicative orders, ordered torus enumerations, and every JSON field.
4. **Full Field-by-Field Tamper-Tested Certificates:** Every `--verify-cert` mode recomputes all mathematical sections from scratch and is self-tested against re-hashed forged certificates.
5. **Anti-Overclaim Discipline:** Trivial congruences (such as $3 \mid k$ modulo 9) are separated explicitly from non-trivial torus obstructions, open boundaries (such as $k = 19$ in Problem 02) are stated directly, and mathematical validity is never conflated with unverified historical priority.

---

## Citation

```bibtex
@misc{logvinovich2026fourth,
  author = {Logvinovich, Victor},
  title  = {Unconditional Proof That No Perfect Fourth Power Has Base-10 Digit Sum Equal to 4: A Minimal 5-Prime Covering on the 3D Modular Torus (Z/24Z)^3},
  year   = {2026},
  month  = {December},
  doi    = {10.13140/RG.2.2.15610.73922},
  url    = {https://github.com/Dr-Logvinovich/solved-number-theory-problems/tree/main/01_fourth_power_digit_sum_4}
}

@misc{logvinovich2026higher,
  author = {Logvinovich, Victor},
  title  = {Unconditional Refutation of Base-10 Digit Sum 4 for Higher Powers: Irredundant 3D Torus Coverings for All 3 <= k <= 18 and Complete Galois Classification Over Q(sqrt(2), sqrt(3), sqrt(5))},
  year   = {2026},
  month  = {December},
  url    = {https://www.researchgate.net/publication/420012982_Unconditional_Refutation_of_Base-10_Digit_Sum_4_for_Higher_Powers_Irredundant_3D_Torus_Coverings_for_All_3_k_18_and_Complete_Galois_Classification_Over_Q2_3_5}
}
```
