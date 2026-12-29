# Solved Number Theory Problems

**Author:** Victor Logvinovich ([ORCID: 0009-0007-2040-6955](https://orcid.org/0009-0007-2040-6955), `lomakez@icloud.com`)  
**License:** MIT License (Open Science, Deterministic, Zero-RNG)

An open-science repository of unconditional, finite, machine-verified proofs and deterministic computational audits in number theory—covering Diophantine equations, finite covering systems on modular tori $(\mathbb{Z}/M\mathbb{Z})^d$, exact primality certificates, and dual-codebase standalone verification artifacts (Python, LaTeX, Lean 4).

---

## Registry of Verified Problems

| # | Problem Statement | Method / Domain | Status | Verifier & Certificate SHA-256 |
|:-:|:---|:---|:---|:---|
| **01** | **No perfect fourth power has base-10 digit sum 4** ($n^4 \neq 10^a + 10^b + 10^c + 10^d$, $s_{10}(n^4) \neq 4$) | Minimal 5-prime quartic covering on $(\mathbb{Z}/24\mathbb{Z})^3$ + secondary 9-prime covering on $(\mathbb{Z}/72\mathbb{Z})^3$ + clean-room auditor | **Level-A Unconditional Proof (v1.0.2)** | [`01_fourth_power_digit_sum_4/`](./01_fourth_power_digit_sum_4/) (`bcbbe7cbc6b6f8ae...`) |

---

## Verification Standards

1. **Exact Finite Arithmetic:** Zero probabilistic primality tests, zero heuristics, zero random number generators.
2. **Dual-Codebase Clean-Room Audits:** Every computational proof ships with both a primary prover and a minimal, zero-shared-code clean-room auditor.
3. **Full Field-by-Field Certificate Verification:** JSON proof certificates are verified both by SHA-256 hash and by recomputing and comparing every mathematical field from scratch (with active tamper-detection tests).
4. **Zero External Dependencies:** Pure Python 3 standard library scripts runnable in seconds on any machine.
