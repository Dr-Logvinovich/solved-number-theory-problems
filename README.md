# Solved Number Theory Problems

**Author:** Victor Logvinovich ([ORCID: 0009-0007-2040-6955](https://orcid.org/0009-0007-2040-6955), `lomakez@icloud.com`)  
**License:** MIT License (Open Science, Deterministic, Zero-RNG)

An open-science repository of unconditional, finite, machine-verified proofs and deterministic computational audits in number theory—covering Diophantine equations, finite covering systems on modular tori $(\mathbb{Z}/M\mathbb{Z})^d$, exact primality certificates, Galois descent, and dual-codebase standalone verification artifacts (Python, LaTeX, Lean 4).

---

## Registry of Verified Problems

| # | Problem Statement | Method / Domain | Status & Preprint DOI | Folder & Certificate SHA-256 |
|:-:|:---|:---|:---|:---|
| **01** | **No perfect fourth power has base-10 digit sum 4** ($n^4 \neq 10^a + 10^b + 10^c + 10^d$, $s_{10}(n^4) \neq 4$) | Minimal 5-prime quartic covering on $(\mathbb{Z}/24\mathbb{Z})^3$ + secondary 9-prime covering on $(\mathbb{Z}/72\mathbb{Z})^3$ + clean-room auditor | **Level-A Proven (v1.0.2)**<br>[DOI: 10.13140/RG.2.2.15610.73922](https://doi.org/10.13140/RG.2.2.15610.73922) | [`01_fourth_power_digit_sum_4/`](./01_fourth_power_digit_sum_4/) (`bcbbe7cbc6b6f8ae...`) |
| **02** | **Higher powers with base-10 digit sum 4** ($s_{10}(n^k) \neq 4$ for all $3 \le k \le 18$, $59.38\%$ of mod-$9$-surviving $k$, + full classification of $\alpha^4$ over $\mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5})$) | Exact mod-9 dichotomy + 6 irredundant 3D torus coverings ($k \in \{4,5,7,11,13,17\}$, 21 Lucas-certified primes, $155\,565$ ordered cells) + Galois descent + clean-room auditor | **Level-A Proven (v1.0.0)** | [`02_higher_powers_digit_sum_4/`](./02_higher_powers_digit_sum_4/) (`7243aabe80784994...`) |

---

## Verification Standards

1. **Exact Finite Arithmetic:** Zero probabilistic primality tests, zero heuristics, zero random number generators.
2. **Dual-Codebase Clean-Room Audits:** Every computational proof ships with both a primary prover and a minimal, zero-shared-code clean-room auditor.
3. **Full Field-by-Field Certificate Verification:** JSON proof certificates are verified both by SHA-256 hash and by recomputing and comparing every mathematical field from scratch (with active tamper-detection tests).
4. **Zero External Dependencies:** Pure Python 3 standard library scripts runnable in seconds on any machine.
