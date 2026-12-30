import BealeCollatz.WeylGeometricInstantiation
namespace BealeCollatz.Diagonal44Instantiation
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.WeylGeometricInstantiation
theorem beale_collatz_step10_diag44_instantiated_closure
    (R_trunc E_diag E_cross : ℕ → ℚ) (r : ℕ → ℕ)
    (h_barina : BarinaBaseFloor (fun k n => TrustedCore.collatzIter k n))
    (h_shell_decomp : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s|)
    (h_diag_decomp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_diag B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ (r B_s) : ℕ) : ℝ) / 4))| + (((LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2 : ℚ) : ℝ))
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |R_trunc B_s|)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    GlobalClosureStatement.GlobalConvergenceStatement := by
  exact beale_collatz_step9c_weyl_floor_instantiated_closure
    R_trunc E_diag E_cross r (fun _ => 44)
    h_barina h_shell_decomp (fun _ _ => le_rfl) h_diag_decomp h_weyl h_trunc
end BealeCollatz.Diagonal44Instantiation
