import BealeCollatz.FejerTentDischarge
namespace BealeCollatz.WeylGeometricInstantiation
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.FejerTentDischarge
theorem weyl_geometric_floor_200_11_exact :
    (11 : ℚ) / 201 ≤ (1 : ℚ) / (((200 : ℚ) + 1) * ((1 : ℚ) / 11)) := by
  norm_num
theorem beale_collatz_step9c_weyl_floor_instantiated_closure
    (R_trunc E_diag E_cross : ℕ → ℚ) (r k : ℕ → ℕ)
    (h_barina : BarinaBaseFloor (fun k n => TrustedCore.collatzIter k n))
    (h_shell_decomp : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s|)
    (hk : ∀ B_s : ℕ, 72 ≤ B_s → 44 ≤ k B_s)
    (h_diag_decomp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_diag B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ (r B_s) : ℕ) : ℝ) / 4))| + (((LoneWolfMeasureBound.loneWolfStep (k B_s)).1 + (LoneWolfMeasureBound.loneWolfStep (k B_s)).2 : ℚ) : ℝ))
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |R_trunc B_s|)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    GlobalClosureStatement.GlobalConvergenceStatement := by
  exact beale_collatz_step9b_tent_free_closure
    (fun _ => (11 : ℚ) / 201) R_trunc E_diag E_cross r k (fun _ => 200) (fun _ => (1 : ℚ) / 11)
    h_barina h_shell_decomp hk h_diag_decomp h_weyl
    (fun _ _ => weyl_geometric_floor_200_11_exact)
    (fun _ _ => le_rfl)
    (fun _ _ => le_rfl)
    h_trunc
end BealeCollatz.WeylGeometricInstantiation
