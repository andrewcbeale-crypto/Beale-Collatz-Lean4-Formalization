import BealeCollatz.WeylBoundaryTruncation
namespace BealeCollatz.DiagonalPairedSwapPartition
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.WeylBoundaryTruncation
theorem diag_decomp_of_twin_wolf_split
    (E_twin E_wolf : ℕ → ℚ) (B_s : ℕ)
    (h_twin : (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))|)
    (h_wolf : |E_wolf B_s| ≤ (LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2) :
    (|E_twin B_s + E_wolf B_s| : ℝ) ≤
      |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))| +
      (((LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2 : ℚ) : ℝ) := by
  have h_tri : |E_twin B_s + E_wolf B_s| ≤ |E_twin B_s| + |E_wolf B_s| := abs_add_le _ _
  have h_tri_real : (|E_twin B_s + E_wolf B_s| : ℝ) ≤ (|E_twin B_s| : ℝ) + (|E_wolf B_s| : ℝ) := by
    exact_mod_cast h_tri
  have h_wolf_real : (|E_wolf B_s| : ℝ) ≤ (((LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2 : ℚ) : ℝ) := by
    exact_mod_cast h_wolf
  linarith
theorem beale_collatz_step9_1_diag_split_closure
    (E_low E_margin E_twin E_wolf E_cross : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun k n => TrustedCore.collatzIter k n))
    (h_four_band : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) =
      (286 : ℚ) / 10 ^ 13 + E_low B_s + E_margin B_s + (E_twin B_s + E_wolf B_s) + E_cross B_s)
    (h_low : ∀ B_s : ℕ, 72 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401)
    (h_margin : ∀ B_s : ℕ, 72 ≤ B_s → |E_margin B_s| ≤ (1 : ℚ) / 2000)
    (h_twin : ∀ B_s : ℕ, 72 ≤ B_s → (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))|)
    (h_wolf : ∀ B_s : ℕ, 72 ≤ B_s → |E_wolf B_s| ≤ (LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2)
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |weylBoundaryTrunc B_s|) :
    GlobalClosureStatement.GlobalConvergenceStatement := by
  exact beale_collatz_step9_3_trunc_discharged_closure
    E_low E_margin (fun B_s => E_twin B_s + E_wolf B_s) E_cross (fun B_s => B_s)
    h_barina h_four_band h_low h_margin
    (fun B_s hB => diag_decomp_of_twin_wolf_split E_twin E_wolf B_s (h_twin B_s hB) (h_wolf B_s hB))
    h_weyl
end BealeCollatz.DiagonalPairedSwapPartition
