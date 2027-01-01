import BealeCollatz.ZeroBaseFloorClosure
import BealeCollatz.DiagonalPairedSwapPartition
namespace BealeCollatz.ZeroBaseFloorUnification
open scoped BigOperators
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.FejerTentDischarge BealeCollatz.WeylBoundaryTruncation BealeCollatz.DiagonalPairedSwapPartition BealeCollatz.ZeroBaseFloorClosure
def unifiedFejerShellWeight (B_s x : ℕ) : ℚ := if 72 ≤ B_s then fejerRatPoly 200 (driftPhase44Rat B_s x) else 0
theorem unifiedFejerShellWeight_nonneg (B_s x : ℕ) : 0 ≤ unifiedFejerShellWeight B_s x := by
  unfold unifiedFejerShellWeight
  split_ifs
  · exact fejerRatPoly_nonneg 200 (driftPhase44Rat B_s x)
  · exact le_rfl
theorem beale_collatz_phaseA_unified_1_to_infty_closure (E_low E_margin E_twin E_wolf E_cross : ℕ → ℚ) (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, TrustedCore.collatzIter k x = 1)) (h_four_band : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) = (286 : ℚ) / 10 ^ 13 + E_low B_s + E_margin B_s + (E_twin B_s + E_wolf B_s) + E_cross B_s) (h_low : ∀ B_s : ℕ, 72 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401) (h_margin : ∀ B_s : ℕ, 72 ≤ B_s → |E_margin B_s| ≤ (1 : ℚ) / 2000) (h_twin : ∀ B_s : ℕ, 72 ≤ B_s → (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))|) (h_wolf : ∀ B_s : ℕ, 72 ≤ B_s → |E_wolf B_s| ≤ (DiagonalShellClosure.loneWolfStep 44).1 + (DiagonalShellClosure.loneWolfStep 44).2) (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |weylBoundaryTrunc B_s|) : GlobalConvergenceStatement :=
  beale_collatz_step9_1_diag_split_closure E_low E_margin E_twin E_wolf E_cross h_barina h_four_band h_low h_margin h_twin h_wolf h_weyl
end BealeCollatz.ZeroBaseFloorUnification
