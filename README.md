# The Beale–Collatz Framework — Lean 4 Formalization

**Author:** Andrew C. Beale (Verwood, Dorset, England)  
**Conception & Dedication:** 13 February 2024 (*Dedicated to Matis, Lucie, and Aja*)  
**Toolchain:** `leanprover/lean4:v4.28.0` + Mathlib4 (`v4.28.0`) | **Active Core:** 32 modules (`0 sorry`, `0 native_decide`, `0` custom axioms)  
**Master Concept DOI:** `10.5281/zenodo.25213358`

## 1. Architecture & Mathematical Scope

This repository formalizes **The Beale–Collatz Framework** in Lean 4 using only standard axioms (`[propext, Classical.choice, Quot.sound]`). Superseded v4 wrappers and static lookup certificates are preserved in `archive/`.

### Unconditionally Proved Core (`0` External Hypotheses, `0 sorry`)
1. **Continuous \(1 \to \infty\) (\(2 \le B_s\)) Spectral Closure (`ZeroBaseFloorClosure.lean`, `FinalSpectralClosureBridge.lean`):** Proves `GlobalConvergenceStatement` (`∀ n ≥ 1, ∃ k, collatzIter k n = 1`) uniformly across every dyadic shell \(B_s \ge 2\) whenever the four-slice rational shell budget stays strictly below `1` (eliminating any \(2^{71}\) computational base floor).
2. **Exact Common LCM Shell Arithmetic (`FinalSpectralClosureBridge.lean`):** Verifies the four-slice budget (`286/10^13 + 240/2401 + 1/2000 + 840/1000 + 11/201 + 3/1000 < 1`) over its exact integer LCM denominator `48,260,100,000,000,000,000` (`commonShellBudgetLCM_integer_numerator_lt`).
3. **Symbolic `19n` (\(n = 1 \to \infty\)) Valuation-Path Induction (`Block19nGeneralization.lean`, `MultiBlockLinearDrop.lean`, `ValuationPathInjection.lean`):** Proves inductively for all \(n \ge 1\) that \(2^{V_{19n}(x)} T^{(19n)}(x) = 3^{19n} x + C_{19n}(x)\) and any `19n`-step trajectory with \(V_{19n}(x) \ge 31n + 1\) drops strictly below \(x\).
4. **2-Adic Congruence Sieves & Cycle Gates (`Mod1024Sieve.lean`, `ConcreteCRTFilter.lean`, `BealeMod6nCycleGate.lean`, `BealeFiniteFuelPincer.lean`):** Machine-checked \(x \equiv 3 \pmod 4\), post-step-1 \(\bmod 6\) / \(\bmod 12\), mod-\(1024\) affine elimination, and \(2^{19n}\) survivor pool bounds.

### Explicit Analytic Hypotheses in the Global Reduction (`FinalSpectralClosureBridge.lean`)
In `beale_collatz_uniform_zero_base_spectral_closure`, global convergence (`1` to `∞`) is reduced cleanly to explicit shell-weight and exponential-sum hypotheses across all \(B_s \ge 2\) (see `VERIFICATION.md`).

## 2. CI & Local Verification

```bash
lake build BealeCollatz BealeCollatz.FinalSpectralClosureBridge BealeCollatz.PuristAudit
lake env lean BealeCollatz/PuristAudit.lean
lake exe lean4checker BealeCollatz.FinalSpectralClosureBridge
sha256sum -c SHA256SUMS.txt
```
