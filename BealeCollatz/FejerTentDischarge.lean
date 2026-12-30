import BealeCollatz.RatCosAnalyticBound
import BealeCollatz.WaveShellClosure
namespace BealeCollatz.FejerTentDischarge
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerSpectralSplit BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure
open BealeCollatz.RatCosAnalyticBound BealeCollatz.WaveShellClosure
theorem one_le_fejerRatPoly200_of_passes44 {B_s x : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hpass : passes44StepCeiling x = true) :
    (1 : ℚ) ≤ fejerRatPoly 200 (driftPhase44Rat B_s x) := by
  have h_approx := fejer200_driftPhase44_real_sub_rat_lt_margin hB hx hpass
  have h_split := fejerKernel_diag_offdiag_split 200 (by norm_num) (driftShiftReal B_s x)
  have h_cos_ge_half : ∀ m ∈ Finset.range 200, ∀ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
      (1 : ℝ) / 2 ≤ Real.cos (((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x) := by
    intro m hm n hn
    have hm' : m < 200 := Finset.mem_range.mp hm
    have hn' : n < 200 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have h_abs := driftPhase44_offdiag_abs_le_one hB hx hpass hm' hn'
    have h_cast : (((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x) = ((((m : ℚ) - (n : ℚ)) * driftPhase44Rat B_s x : ℚ) : ℝ) := by
      unfold driftShiftReal; push_cast; ring
    have h_u_le : |((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x| ≤ 1 := by simpa [h_cast] using h_abs
    have h_sq : (((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x), abs_nonneg (((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x)]
    have h_taylor := Real.one_sub_sq_div_two_le_cos (((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x)
    linarith
  have h_sum_ge : (39800 : ℝ) * ((1 : ℝ) / 2) ≤
      ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
        Real.cos (((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x) := by
    calc (39800 : ℝ) * ((1 : ℝ) / 2)
      _ = ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n), ((1 : ℝ) / 2) := by
          have h_card : ∀ m ∈ Finset.range 200, ((Finset.range 200).filter (fun n => m ≠ n)).card = 199 := by
            intro m hm
            have h_eq : (Finset.range 200).filter (fun n => m ≠ n) = (Finset.range 200).erase m := by ext n; simp [ne_comm]
            rw [h_eq, Finset.card_erase_of_mem hm, Finset.card_range]
          simp only [Finset.sum_const, nsmul_eq_mul]
          have h_in : ∑ m ∈ Finset.range 200, (((Finset.range 200).filter (fun n => m ≠ n)).card : ℝ) * ((1 : ℝ) / 2) =
              ∑ m ∈ Finset.range 200, (199 : ℝ) * ((1 : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun m hm => by rw [h_card m hm]
          rw [h_in, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
      _ ≤ ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
            Real.cos (((m : ℝ) - (n : ℝ)) * driftShiftReal B_s x) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => h_cos_ge_half m hm n hn
  have h_fk_ge : (201 : ℝ) / 2 ≤ fejerKernel 200 (driftShiftReal B_s x) := by
    rw [h_split]
    norm_num at h_sum_ge ⊢
    linarith
  have h_abs_bounds := abs_lt.mp h_approx
  have h_rat_real : (1 : ℝ) ≤ (fejerRatPoly 200 (driftPhase44Rat B_s x) : ℝ) := by linarith
  exact_mod_cast h_rat_real
theorem one_le_fejerRatPoly200_of_oddGhostSurvives {B_s x : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hsurv : oddGhostSurvives x) : (1 : ℚ) ≤ fejerRatPoly 200 (driftPhase44Rat B_s x) := by
  have h1 : (1 : ℚ) ≤ concreteShellWeight x := one_le_concreteShellWeight_of_oddGhostSurvives B_s hB x hx hsurv
  have hpass : passes44StepCeiling x = true := by
    unfold concreteShellWeight at h1; split_ifs at h1 with hp; exact hp; norm_num at h1
  exact one_le_fejerRatPoly200_of_passes44 hB hx hpass
theorem beale_collatz_step9b_tent_free_closure
    (W_env R_trunc E_diag E_cross : ℕ → ℚ) (r k H : ℕ → ℕ) (s_inv : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun k n => TrustedCore.collatzIter k n))
    (h_shell_decomp : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s|)
    (hk : ∀ B_s : ℕ, 72 ≤ B_s → 44 ≤ k B_s)
    (h_diag_decomp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_diag B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ (r B_s) : ℕ) : ℝ) / 4))| + (((LoneWolfMeasureBound.loneWolfStep (k B_s)).1 + (LoneWolfMeasureBound.loneWolfStep (k B_s)).2 : ℚ) : ℝ))
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ W_env B_s + |R_trunc B_s|)
    (h_geom : ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ (1 : ℚ) / (((H B_s : ℚ) + 1) * s_inv B_s))
    (hH : ∀ B_s : ℕ, 72 ≤ B_s → 200 ≤ H B_s)
    (hs : ∀ B_s : ℕ, 72 ≤ B_s → 1 / 11 ≤ s_inv B_s)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    GlobalClosureStatement.GlobalConvergenceStatement := by
  refine beale_collatz_step3_unconditional_closure (fun b x => fejerRatPoly 200 (driftPhase44Rat b x)) E_diag E_cross h_barina
    (fun B_s _ x _ => fejerRatPoly_nonneg 200 (driftPhase44Rat B_s x))
    (fun B_s hB x hx hsurv => one_le_fejerRatPoly200_of_oddGhostSurvives hB hx hsurv)
    (fun B_s hB => FejerSpectralSplit.fejer_shell_h_err_bound_of_spectral_bands
      (∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x))
      ((286 : ℚ) / 10 ^ 13) ((240 : ℚ) / 2401) ((1 : ℚ) / 2000) (E_diag B_s) (E_cross B_s)
      (Finset.sum_nonneg fun x _ => fejerRatPoly_nonneg 200 (driftPhase44Rat B_s x))
      (by norm_num) le_rfl (h_shell_decomp B_s hB) le_rfl le_rfl)
    (fun B_s hB => DiagonalShellClosure.diagonal_shell_bound_of_partition (E_diag B_s) (r B_s) (k B_s) (hk B_s hB) (h_diag_decomp B_s hB))
    (WeylCarryGeometricBound.weyl_cross_envelope_of_sin_floor W_env R_trunc E_cross H s_inv h_weyl h_geom hH hs h_trunc)
end BealeCollatz.FejerTentDischarge
