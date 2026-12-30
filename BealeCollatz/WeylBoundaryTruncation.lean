import BealeCollatz.FourBandShellSplit
namespace BealeCollatz.WeylBoundaryTruncation
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.FourBandShellSplit
def weylBoundaryTrunc (B_s : ℕ) : ℚ :=
  ((200 : ℚ) * (3 : ℚ) ^ 44) / ((2 : ℚ) ^ (B_s - 1))
theorem weylBoundaryTrunc_nonneg (B_s : ℕ) : 0 ≤ weylBoundaryTrunc B_s := by
  unfold weylBoundaryTrunc; positivity
theorem weylBoundaryTrunc_le_three_thousandths (B_s : ℕ) (hB : 72 ≤ B_s) :
    |weylBoundaryTrunc B_s| ≤ (3 : ℚ) / 1000 := by
  rw [abs_of_nonneg (weylBoundaryTrunc_nonneg B_s)]
  unfold weylBoundaryTrunc
  have h_exp : 71 ≤ B_s - 1 := by omega
  have h_pow : ((2 : ℚ) ^ 71) ≤ (2 : ℚ) ^ (B_s - 1) := by
    exact pow_le_pow_right₀ (by norm_num) h_exp
  have h_pos71 : (0 : ℚ) < (2 : ℚ) ^ 71 := by positivity
  calc ((200 : ℚ) * (3 : ℚ) ^ 44) / ((2 : ℚ) ^ (B_s - 1))
    _ ≤ ((200 : ℚ) * (3 : ℚ) ^ 44) / ((2 : ℚ) ^ 71) := by
        exact div_le_div_of_nonneg_left (by positivity) h_pos71 h_pow
    _ ≤ (3 : ℚ) / 1000 := by norm_num
theorem beale_collatz_step9_3_trunc_discharged_closure
    (E_low E_margin E_diag E_cross : ℕ → ℚ) (r : ℕ → ℕ)
    (h_barina : BarinaBaseFloor (fun k n => TrustedCore.collatzIter k n))
    (h_four_band : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) =
      (286 : ℚ) / 10 ^ 13 + E_low B_s + E_margin B_s + E_diag B_s + E_cross B_s)
    (h_low : ∀ B_s : ℕ, 72 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401)
    (h_margin : ∀ B_s : ℕ, 72 ≤ B_s → |E_margin B_s| ≤ (1 : ℚ) / 2000)
    (h_diag_decomp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_diag B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ (r B_s) : ℕ) : ℝ) / 4))| + (((LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2 : ℚ) : ℝ))
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |weylBoundaryTrunc B_s|) :
    GlobalClosureStatement.GlobalConvergenceStatement := by
  exact beale_collatz_step11_four_band_split_closure
    E_low E_margin weylBoundaryTrunc E_diag E_cross r
    h_barina h_four_band h_low h_margin h_diag_decomp h_weyl
    (fun B_s hB => weylBoundaryTrunc_le_three_thousandths B_s hB)
end BealeCollatz.WeylBoundaryTruncation
