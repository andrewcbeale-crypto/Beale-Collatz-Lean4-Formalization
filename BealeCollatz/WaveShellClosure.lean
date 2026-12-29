import BealeCollatz.FejerShellClosure
import BealeCollatz.DiagonalShellClosure
import BealeCollatz.WeylCarryGeometricBound
namespace BealeCollatz.WaveShellClosure
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.DiagonalShellClosure BealeCollatz.WeylCarryGeometricBound
theorem beale_collatz_step9a_wave_unified_closure
    (W_env R_trunc E_diag E_cross : ℕ → ℚ) (r k H : ℕ → ℕ) (s_inv : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun k n => TrustedCore.collatzIter k n))
    (h_w_tent : ∀ B_s : ℕ, 72 ≤ B_s → ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → 2 * (1 - |driftShiftReal B_s x| / driftWindowReal B_s x) ≤ (fejerRatPoly 200 (driftPhase44Rat B_s x) : ℝ))
    (h_shell_decomp : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s|)
    (hk : ∀ B_s : ℕ, 72 ≤ B_s → 44 ≤ k B_s)
    (h_diag_decomp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_diag B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ (r B_s) : ℕ) : ℝ) / 4))| + (((LoneWolfMeasureBound.loneWolfStep (k B_s)).1 + (LoneWolfMeasureBound.loneWolfStep (k B_s)).2 : ℚ) : ℝ))
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ W_env B_s + |R_trunc B_s|)
    (h_geom : ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ (1 : ℚ) / (((H B_s : ℚ) + 1) * s_inv B_s))
    (hH : ∀ B_s : ℕ, 72 ≤ B_s → 200 ≤ H B_s)
    (hs : ∀ B_s : ℕ, 72 ≤ B_s → 1 / 11 ≤ s_inv B_s)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    GlobalClosureStatement.GlobalConvergenceStatement :=
  beale_collatz_item8_instantiated_closure E_diag E_cross h_barina h_w_tent h_shell_decomp
    (fun B_s hB => diagonal_shell_bound_of_partition (E_diag B_s) (r B_s) (k B_s) (hk B_s hB) (h_diag_decomp B_s hB))
    (weyl_cross_envelope_of_sin_floor W_env R_trunc E_cross H s_inv h_weyl h_geom hH hs h_trunc)
end BealeCollatz.WaveShellClosure
