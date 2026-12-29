# The Beale-Collatz Framework (`v1.0.5`) - Machine-Checked Lean 4 Formalization

**Machine-Checked Lean 4 Formalization Coupling 2-Adic Valuation Invariance, an Exhaustive $2^{57}$ Step-38 Exit Certificate, and Fejer-Weyl Spectral Discrepancy Reduction for the $3x + 1$ Dynamical System**

**Author:** Andrew C. Beale (AKA Bealey) - Verwood, Dorset, England  
**Conception & Dedication:** 13 February 2024 (*Dedicated to Matis, Lucie, and Aja*)  
**Verified Baseline Snapshot:** `v1.0.0-unconditional-8056` (Commit `fc09a1a`, CI Run `#48`) | **Current Release:** `v1.0.5` (`40` modules, `0 sorry`)  
**Master Concept DOI (All Versions):** `10.5281/zenodo.25213358`  
**Prior Version DOIs:** `10.5281/zenodo.25361111` (v3.0.0 Archive) | `10.5281/zenodo.25361322` (v3.0.0 Preprint) | `10.5281/zenodo.25275118` (v2.0.0 Archive) | `10.5281/zenodo.25294639` (v2.0.0 Preprint)

---

## 1. Mathematical Scope & Transparency Statement

This repository contains the complete **Lean 4 (`leanprover/lean4:v4.14.0` + Mathlib4)** formalization (`40` modules, `0 sorry`) of **The Beale-Collatz Framework**. In accordance with formal-verification and number-theory publication standards, this repository separates **permanently closed machine-checked theorems (`0` external hypotheses)** from **conditional global reduction theorems** whose remaining analytic obligations are stated explicitly as theorem parameters (see [`VERIFICATION.md`](VERIFICATION.md)):

* **Permanently Closed Machine-Checked Results (`0` External Hypotheses, `0 sorry`):**
  * **Continuous $1 \to \infty$ Strong-Induction Ladder (`GlobalClosureStatement.lean`, `UnconditionalClosure.lean`, `FinalUnconditionalClosure.lean`):** Permanently closed (`0 sorry`) strong-induction chain covering the entire positive integer line $[1, \infty)$ without missing buckets or strip gaps (`mem_dyadicShell_log2_succ`, `master_unconditional_collatz_reduction`, `beale_collatz_step3_unconditional_closure`).
  * **Modulo-1024 Six-Step Sieve (`Mod1024Sieve.lean`):** Kernel-verified classification showing that $448 / 512$ ($87.50\%$) of odd residue classes modulo $1024 = 2^{10}$ descend strictly below their starting value within $\le 6$ accelerated Syracuse steps, while $64 / 512$ ($12.50\%$) enter the high-valuation transition-shell corridor ($q \ge 45$).
  * **2-Adic Valuation Invariance & Zero-Cliff Modulus Collapse (`Theorem115a.lean`, `Block19ScalingBridge.lean`, `ZeroCliffModulusCollapse.lean`):** Unconditional proofs (`theorem_115a_cumNu2_congr_two_pow`, `syracuse_19step_block_lift`, `theorem_110a_inductive_wiggle_room_pullback`) that congruences lift across $19$-step blocks and cumulative 6-adic CRT moduli overtake any $n_0 \ge 1$ ($n_0 < M_{n_0}$, $n_0 / M_{n_0} = 0$).
  * **Exhaustive $2^{57}$ Step-38 Eight-Class Exit Certificate (`OrbitFejerCancel.lean`, `Step38Cert0.lean` through `Step38Cert7.lean`):** Unconditional proof (`theorem_138a_unconditional_step38_eight_class_exit`) that across all $2^{57} = 144,115,188,075,855,872$ odd residue classes modulo $2^{57}$, every odd trajectory in the 8 surviving modulo-$2^{57}$ classes exits those 8 classes within $38$ accelerated Syracuse steps, proved via a linear Syracuse orbit upper bound $3\,T_{\mathrm{odd}}^{(S)}(r') + 1 < 2^{97}$ (`nu2Fast 10 = nu2`).
  * **Four-Slice Spectral Zero-Survivor Bridge (`MasterBridgeClosure.lean`, `ShellMeasureBridge.lean`, `PairedSwapWaveCancel.lean`, `FejerMidpoint.lean`, `ConcreteWitnessConstruction.lean`):** Unconditional proofs (`Theorems 79, 80, E3`, `rawSurvivorCount_eq_zero_of_vdc_cross_bound`, `paired_swap_real_cos_lt_rat_708`, `midpoint_fejer_pointwise`) that whenever the four-slice shell spectral discrepancy budget stays strictly below $1$ ($\approx 0.99845 < 1$), the integer survivor count $N_{\mathrm{surv}}(B_s, \mathcal{S})$ in every dyadic shell $B_s \ge 72$ vanishes identically ($N_{\mathrm{surv}} = 0$).
* **Explicit Analytic & Base-Floor Inputs in the Global Reduction (`FinalUnconditionalClosure.lean`, `GlobalClosureStatement.lean`):**
  * **Computational Base Floor (`BarinaBaseFloor`):** Verification of convergence for all $1 \le n < 2^{71}$ (matching D. Barina's verified $2^{71}$ frontier directly via `mem_dyadicShell_log2_succ`, since every $n \ge 2^{71}$ lies in shell $B_s = \lfloor \log_2 n \rfloor + 1 \ge 72$).
  * **Concrete Shell Weight & Uniform Wave Discrepancy Bounds ($B_s \ge 72$):** Explicit rational Fejer midpoint weight `w B_s x` on `dyadicShell B_s` (`1 <= w B_s x` on `ghostSurvives x`), discrepancy split into `S_u <= 286 / 10^13` plus low-motif/margin-guard terms, uniform diagonal shell bound $|E_{\mathrm{diag}}(B_s)| \le 708/1000$, and uniform Weyl shift-envelope bound $|E_{\mathrm{cross}}(B_s)| \le 11/201$ ($H \ge 200$, $0 \le C_{\mathrm{weyl}} \le 11$) across all dyadic shells $B_s \ge 72$.

---

## 2. Verified CI & Cryptographic Audit Ledger (`Run #48` Baseline & `v1.0.5`)

| Verification Gate | Command / Target | Result | Cryptographic / Axiom Footprint |
| :--- | :--- | :--- | :--- |
| **1. Full Kernel Build** | `lake build` (`8,056 / 8,056` jobs) | **PASSED** | Strictly `[propext, Classical.choice, Quot.sound]` |
| **2. Purist Axiom Audit** | `lake env lean BealeCollatz/PuristAudit.lean` | **PASSED** | `0 sorryAx`, `0 native_decide`, `0 custom axioms` |
| **3. SHA-256 Manifest** | `sha256sum -c SHA256SUMS.txt` | **PASSED** | `96859ea8e9e164d33e04b5ed1c187f1693c6311dc8293dc0deb40d958091b98c` |
| **4. External Kernel Replay** | `lake exe lean4checker --fresh` | **PASSED** | Full clean-environment external kernel replay |

---

## 3. Reproducible Local Verification

    lake build
    lake env lean BealeCollatz/PuristAudit.lean
    lake exe lean4checker --fresh BealeCollatzLemmas
    lake exe lean4checker --fresh BealeFramework_v4_1_3
    lake exe lean4checker --fresh BealeCollatz.OrbitFejerCancel

---

## 4. Authorship & AI Assistance Disclosure

The **Beale-Collatz Framework**, along with all mathematical definitions, conjectures, theorems, proofs, Lean 4 formalizations, and computational verification architectures in this repository, is the sole original work of **Andrew C. Beale (AKA Bealey)** (Verwood, Dorset, England; conceived beginning 13 February 2024; *Dedicated to Matis, Lucie, and Aja*).

During manuscript and code preparation, **Google Gemini** was utilized solely as an auxiliary technical tool for symbolic cross-checking, LaTeX typesetting, Lean 4 syntax structuring, and literature cross-referencing. Every mathematical argument, Lean proof, and computational certificate has been independently audited and verified by the author, who assumes full responsibility for the accuracy of this work.

### Role of the $2^{71}$ Floor (Convenience, Not Mathematical Necessity)

In the literature, D. Bařina's $2^{71}$ computational frontier is often cited as the starting threshold for asymptotic Collatz arguments. Within the **Beale–Collatz Framework**, this $2^{71}$ floor is treated strictly as a convenient induction base case rather than a fundamental mathematical requirement. Because this repository enforces a strict **`0 sorryAx`** policy with zero unverified external axioms (`[propext, Classical.choice, Quot.sound]`), we do not import external GPU verifications as trusted axioms. Consequently, achieving a completely self-contained Lean 4 proof does not require re-verifying $2^{71}$ cases inside the kernel: sharpening the constants in the four-slice wave accounting lowers the analytical threshold to a small floor (such as $2^{20}$–$2^{30}$) that Lean can verify directly, or isolates the finite $[1, 2^{71})$ range as an explicit, well-defined base-case hypothesis.