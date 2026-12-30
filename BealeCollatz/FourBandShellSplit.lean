import BealeCollatz.Diagonal44Instantiation
namespace BealeCollatz.FourBandShellSplit
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.Diagonal44Instantiation
theorem shell_sum_le_budget_of_four_band_split
    (E_low E_margin E_diag E_cross : ℕ → ℚ) (B_s : ℕ)
    (h_split : ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) =
      (286 : ℚ) / 10 ^ 13 + E_low B_s + E_margin B_s + E_diag B_s + E_cross B_s)
    (h_low : |E_low B_s| ≤ (240 : ℚ) / 2401)
    (h_margin : |E_margin B_s| ≤ (1 : ℚ) / 2000) :
    ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) ≤
      (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s| := by
  have h1 : E_low B_s ≤ (240 : ℚ) / 2401 := le_trans (le_abs_self _) h_low
  have h2 : E_margin B_s ≤ (1 : ℚ) / 2000 := le_trans (le_abs_self _) h_margin
  have h3 : E_diag B_s + E_cross B_s ≤ |E_diag B_s + E_cross B_s| := le_abs_self _
  linarith
theorem beale_collatz_step11_four_band_split_closure
    (E_low E_margin R_trunc E_diag E_cross : ℕ → ℚ) (r : ℕ → ℕ)
    (h_barina : BarinaBaseFloor (fun k n => TrustedCore.collatzIter k n))
    (h_four_band : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) =
      (286 : ℚ) / 10 ^ 13 + E_low B_s + E_margin B_s + E_diag B_s + E_cross B_s)
    (h_low : ∀ B_s : ℕ, 72 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401)
    (h_margin : ∀ B_s : ℕ, 72 ≤ B_s → |E_margin B_s| ≤ (1 : ℚ) / 2000)
    (h_diag_decomp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_diag B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ (r B_s) : ℕ) : ℝ) / 4))| + (((LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2 : ℚ) : ℝ))
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |R_trunc B_s|)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    GlobalClosureStatement.GlobalConvergenceStatement := by
  exact beale_collatz_step10_diag44_instantiated_closure
    R_trunc E_diag E_cross r h_barina
    (fun B_s hB => shell_sum_le_budget_of_four_band_split E_low E_margin E_diag E_cross B_s (h_four_band B_s hB) (h_low B_s hB) (h_margin B_s hB))
    h_diag_decomp h_weyl h_trunc
end BealeCollatz.FourBandShellSplit
