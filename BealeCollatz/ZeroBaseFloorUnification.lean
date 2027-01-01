import BealeCollatz.ZeroBaseFloorClosure
import BealeCollatz.DiagonalPairedSwapPartition
namespace BealeCollatz.ZeroBaseFloorUnification
open scoped BigOperators
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.FejerTentDischarge BealeCollatz.WeylBoundaryTruncation BealeCollatz.DiagonalPairedSwapPartition BealeCollatz.ZeroBaseFloorClosure
def unifiedFejerShellWeight (B_s x : ℕ) : ℚ := if 72 ≤ B_s then fejerRatPoly 200 (driftPhase44Rat B_s x) else 0
theorem unifiedFejerShellWeight_nonneg (B_s x : ℕ) : 0 ≤ unifiedFejerShellWeight B_s x := by
  unfold unifiedFejerShellWeight; split_ifs; · exact fejerRatPoly_nonneg 200 (driftPhase44Rat B_s x); · exact le_rfl
theorem not_oddGhostSurvives_of_barina_lt_72 (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, collatzIter k x = 1)) {B_s x : ℕ} (hB_lt : B_s < 72) (hx : x ∈ dyadicShell B_s) : ¬ oddGhostSurvives x := by
  have hx_bounds := Finset.mem_Ico.mp hx; have hx_pos : 1 ≤ x := le_trans (Nat.one_le_two_pow) hx_bounds.1
  have hx_lt71 : x < 2 ^ 71 := lt_of_lt_of_le hx_bounds.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨k, hk⟩ := h_barina x hx_pos hx_lt71; intro hsurv; rcases hsurv with ⟨_, hghost⟩; have hlt := hghost k; rw [hk] at hlt; omega
theorem one_le_unifiedFejerShellWeight_of_oddGhostSurvives (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, collatzIter k x = 1)) {B_s x : ℕ} (hx : x ∈ dyadicShell B_s) (hsurv : oddGhostSurvives x) : (1 : ℚ) ≤ unifiedFejerShellWeight B_s x := by
  unfold unifiedFejerShellWeight; split_ifs with hB; · exact one_le_fejerRatPoly200_of_oddGhostSurvives hB hx hsurv; · exfalso; exact not_oddGhostSurvives_of_barina_lt_72 h_barina (by omega) hx hsurv
