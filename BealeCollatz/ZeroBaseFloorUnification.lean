import BealeCollatz.ZeroBaseFloorClosure
import BealeCollatz.DiagonalPairedSwapPartition
namespace BealeCollatz.ZeroBaseFloorUnification
open scoped BigOperators
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure
open BealeCollatz.FejerTentDischarge BealeCollatz.WeylBoundaryTruncation
open BealeCollatz.DiagonalPairedSwapPartition BealeCollatz.ZeroBaseFloorClosure
def unifiedFejerShellWeight (B_s x : ℕ) : ℚ :=
  if 72 ≤ B_s then fejerRatPoly 200 (driftPhase44Rat B_s x) else 0
theorem unifiedFejerShellWeight_nonneg (B_s x : ℕ) : 0 ≤ unifiedFejerShellWeight B_s x := by
  unfold unifiedFejerShellWeight
  split_ifs
  · exact fejerRatPoly_nonneg 200 (driftPhase44Rat B_s x)
  · exact le_rfl
theorem not_oddGhostSurvives_of_barina_lt_72
    (h_barina : BarinaBaseFloor (fun k n => collatzIter k n))
    {B_s x : ℕ} (hB_lt : B_s < 72) (hx : x ∈ dyadicShell B_s) :
    ¬ oddGhostSurvives x := by
  have hx_bounds := Finset.mem_Ico.mp hx
  have hx_pos : 1 ≤ x := le_trans (Nat.one_le_two_pow) hx_bounds.1
  have hx_lt71 : x < 2 ^ 71 := lt_of_lt_of_le hx_bounds.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨k, hk⟩ := h_barina x hx_pos hx_lt71
  intro hsurv
  rcases hsurv with ⟨_, hghost⟩
  have hlt := hghost k
  rw [hk] at hlt
  omega
theorem one_le_unifiedFejerShellWeight_of_oddGhostSurvives
    (h_barina : BarinaBaseFloor (fun k n => collatzIter k n))
    {B_s x : ℕ} (hx : x ∈ dyadicShell B_s) (hsurv : oddGhostSurvives x) :
    (1 : ℚ) ≤ unifiedFejerShellWeight B_s x := by
  unfold unifiedFejerShellWeight
  split_ifs with hB
  · exact one_le_fejerRatPoly200_of_oddGhostSurvives hB hx hsurv
  · exfalso
    exact not_oddGhostSurvives_of_barina_lt_72 h_barina (by omega) hx hsurv
theorem beale_collatz_phaseA_unified_1_to_infty_closure
    (E_low E_margin E_twin E_wolf E_cross : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun k n => collatzIter k n))
    (h_four_band : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) =
      (286 : ℚ) / 10 ^ 13 + E_low B_s + E_margin B_s + (E_twin B_s + E_wolf B_s) + E_cross B_s)
    (h_low : ∀ B_s : ℕ, 72 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401)
    (h_margin : ∀ B_s : ℕ, 72 ≤ B_s → |E_margin B_s| ≤ (1 : ℚ) / 2000)
    (h_twin : ∀ B_s : ℕ, 72 ≤ B_s → (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))|)
    (h_wolf : ∀ B_s : ℕ, 72 ≤ B_s → |E_wolf B_s| ≤ (LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2)
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |weylBoundaryTrunc B_s|) :
    GlobalConvergenceStatement := by
  refine beale_collatz_zero_base_floor_closure
    unifiedFejerShellWeight
    (fun B_s => if 72 ≤ B_s then E_twin B_s + E_wolf B_s else 0)
    (fun B_s => if 72 ≤ B_s then E_cross B_s else 0)
    (fun B_s _ x _ => unifiedFejerShellWeight_nonneg B_s x)
    (fun B_s _ x hx hsurv => one_le_unifiedFejerShellWeight_of_oddGhostSurvives h_barina hx hsurv)
    (fun B_s hB2 => ?_)
    (fun B_s _ => ?_)
    (fun B_s _ => ?_)
  · by_cases hB : 72 ≤ B_s
    · simp only [hB, ↓reduceIte]
      have h_sum : ∑ x ∈ dyadicShell B_s, unifiedFejerShellWeight B_s x =
          ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) := by
        refine Finset.sum_congr rfl fun x _ => by simp [unifiedFejerShellWeight, hB]
      rw [h_sum]
      exact FejerSpectralSplit.fejer_shell_h_err_bound_of_spectral_bands
        (∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x))
        ((286 : ℚ) / 10 ^ 13) ((240 : ℚ) / 2401) ((1 : ℚ) / 2000)
        (E_twin B_s + E_wolf B_s) (E_cross B_s)
        (Finset.sum_nonneg fun x _ => fejerRatPoly_nonneg 200 (driftPhase44Rat B_s x))
        (by norm_num) le_rfl
        (FourBandShellSplit.shell_sum_le_budget_of_four_band_split E_low E_margin (fun b => E_twin b + E_wolf b) E_cross B_s
          (h_four_band B_s hB) (h_low B_s hB) (h_margin B_s hB))
        le_rfl le_rfl
    · simp only [hB, ↓reduceIte, add_zero, abs_zero]
      have h_sum0 : ∑ x ∈ dyadicShell B_s, unifiedFejerShellWeight B_s x = 0 := by
        refine Finset.sum_eq_zero fun x _ => by simp [unifiedFejerShellWeight, hB]
      rw [h_sum0]
      norm_num
  · by_cases hB : 72 ≤ B_s
    · simp only [hB, ↓reduceIte]
      exact DiagonalShellClosure.diagonal_shell_bound_of_partition (E_twin B_s + E_wolf B_s) B_s 44 le_rfl
        (diag_decomp_of_twin_wolf_split E_twin E_wolf B_s (h_twin B_s hB) (h_wolf B_s hB))
    · simp only [hB, ↓reduceIte, abs_zero]; norm_num
  · by_cases hB : 72 ≤ B_s
    · simp only [hB, ↓reduceIte]
      exact WeylCarryGeometricBound.weyl_cross_envelope_of_sin_floor
        (fun _ => (11 : ℚ) / 201) weylBoundaryTrunc E_cross (fun _ => 200) (fun _ => (1 : ℚ) / 11)
        h_weyl (fun _ _ => WeylGeometricInstantiation.weyl_geometric_floor_200_11_exact)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) weylBoundaryTrunc_le_three_thousandths B_s hB
    · simp only [hB, ↓reduceIte, abs_zero]; norm_num
end BealeCollatz.ZeroBaseFloorUnification
