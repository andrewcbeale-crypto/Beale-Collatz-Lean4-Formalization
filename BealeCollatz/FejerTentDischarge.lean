import BealeCollatz.RatCosAnalyticBound
import BealeCollatz.WaveShellClosure
namespace BealeCollatz.FejerTentDischarge
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerRatPolyApprox BealeCollatz.RatCosAnalyticBound BealeCollatz.WaveShellClosure
theorem one_le_fejerRatPoly200_of_passes44 {B_s x : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hpass : passes44StepCeiling x = true) :
    (1 : ℚ) ≤ FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) := by
  have h_approx := fejer200_driftPhase44_real_sub_rat_lt_margin hB hx hpass
  have h_split := fejerKernel_diag_offdiag_split 200 (by norm_num) (FejerShellClosure.driftPhase44Rat B_s x : ℝ)
  have h_cos_ge_half : ∀ m ∈ Finset.range 200, ∀ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
      (1 : ℝ) / 2 ≤ Real.cos (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) := by
    intro m hm n hn
    have hm' : m < 200 := Finset.mem_range.mp hm
    have hn' : n < 200 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have h_abs := driftPhase44_offdiag_abs_le_one hB hx hpass hm' hn'
    have h_u_le : |((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)| ≤ 1 := by
        have h_eq : ((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ) =
            (((m : ℚ) - (n : ℚ)) * FejerShellClosure.driftPhase44Rat B_s x : ℝ) := by push_cast; ring
        rw [h_eq]; exact_mod_cast h_abs
    have h_sq : (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)),
          abs_nonneg (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ))]
    have h_taylor : 1 - (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) ^ 2 / 2 ≤
          Real.cos (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) :=
        (Real.one_sub_sq_div_two_le_cos)
    have h_half : (1 : ℝ) / 2 ≤ 1 - (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) ^ 2 / 2 := by linarith
    exact le_trans h_half h_taylor
  have h_sum_ge : (39800 : ℝ) * ((1 : ℝ) / 2) ≤
      ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
        Real.cos (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) := by
    calc (39800 : ℝ) * ((1 : ℝ) / 2)
      _ = ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n), ((1 : ℝ) / 2) := by
          have h_card : ∀ m ∈ Finset.range 200, ((Finset.range 200).filter (fun n => m ≠ n)).card = 199 := by
            intro m hm
            have h_eq : (Finset.range 200).filter (fun n => m ≠ n) = (Finset.range 200).erase m := by
              ext n; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
            rw [h_eq, Finset.card_erase_of_mem hm, Finset.card_range]
          simp only [Finset.sum_const, nsmul_eq_mul]; push_cast; norm_num
          have h_in : ∑ m ∈ Finset.range 200, (((Finset.range 200).filter (fun n => m ≠ n)).card : ℝ) * ((1 : ℝ) / 2) =
              ∑ m ∈ Finset.range 200, (199 : ℝ) * ((1 : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun m hm => by rw [h_card m hm]; norm_num
          rw [h_in, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; norm_num
      _ ≤ ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
            Real.cos (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => h_cos_ge_half m hm n hn
  have h_fk_ge : (201 : ℝ) / 2 ≤ fejerKernel 200 (FejerShellClosure.driftPhase44Rat B_s x : ℝ) := by
    rw [h_split]
    linarith
  have h_rat_real : (1 : ℝ) ≤ (FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) : ℝ) := by
    have h_abs := abs_lt.mp h_approx
    linarith
  exact_mod_cast h_rat_real
theorem one_le_fejerRatPoly200_of_oddGhostSurvives {B_s x : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hsurv : oddGhostSurvives x) : (1 : ℚ) ≤ FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) := by
  have h1 : (1 : ℚ) ≤ concreteShellWeight x := one_le_concreteShellWeight_of_oddGhostSurvives B_s hB x hx hsurv
  have hpass : passes44StepCeiling x = true := by
    unfold concreteShellWeight at h1; split_ifs at h1 with hp; exact hp; norm_num at h1
  exact one_le_fejerRatPoly200_of_passes44 hB hx hpass

theorem beale_collatz_step9b_tent_free_closure
    (W_env R_trunc E_diag E_cross : ℕ → ℚ) (r k H : ℕ → ℕ) (s_inv : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, TrustedCore.collatzIter k x = 1))
    (h_shell_decomp : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s|)
    (hk : ∀ B_s : ℕ, 72 ≤ B_s → 44 ≤ k B_s)
    (h_diag_decomp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_diag B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ (r B_s) : ℕ) : ℝ) / 4))| + (((DiagonalShellClosure.loneWolfStep (k B_s)).1 + (DiagonalShellClosure.loneWolfStep (k B_s)).2 : ℚ) : ℝ))
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ W_env B_s + |R_trunc B_s|)
    (h_geom : ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ (1 : ℚ) / (((H B_s : ℚ) + 1) * s_inv B_s))
    (hH : ∀ B_s : ℕ, 72 ≤ B_s → 200 ≤ H B_s)
    (hs : ∀ B_s : ℕ, 72 ≤ B_s → 1 / 11 ≤ s_inv B_s)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    TrustedCore.GlobalConvergenceStatement := by
  exact global_collatz_convergence_of_fejer_weyl h_barina oddGhostSurvives not_oddGhostSurvives_descends
    (fun B_s hB => { mainTerm := (286 : ℚ) / 10 ^ 13, errorTerm := (∑ x ∈ dyadicShell B_s, FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x)) - (286 : ℚ) / 10 ^ 13, h_nonneg_main := by positivity, h_majorant := by have hsum := rawSurvivorCount_le_weight_sum B_s oddGhostSurvives (fun x => FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x)) (fun x _ => FejerRationalPolynomial.fejerRatPoly_nonneg 200 (FejerShellClosure.driftPhase44Rat B_s x)) (fun x hx hsurv => one_le_fejerRatPoly200_of_oddGhostSurvives hB hx hsurv); linarith })
    (fun b => E_diag b + E_cross b) E_diag E_cross W_env R_trunc H 11
    (fun _ _ => le_rfl)
    (fun B_s hB => by dsimp only; have h_upper := h_shell_decomp B_s hB; have h_nonneg : 0 ≤ ∑ x ∈ dyadicShell B_s, FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) := Finset.sum_nonneg fun x _ => FejerRationalPolynomial.fejerRatPoly_nonneg 200 (FejerShellClosure.driftPhase44Rat B_s x); rw [abs_sub_le_iff]; constructor; · linarith; · have h_abs_nn : 0 ≤ |E_diag B_s + E_cross B_s| := abs_nonneg _; linarith)
    (fun _ _ => rfl) (fun B_s hB => DiagonalShellClosure.diagonal_shell_bound_of_partition (E_diag B_s) (r B_s) (k B_s) (hk B_s hB) (h_diag_decomp B_s hB))
    h_weyl (fun B_s hB => by have h1 := h_geom B_s hB; have hH_pos : (0 : ℚ) < (H B_s : ℚ) + 1 := by positivity
      have hs_pos : (0 : ℚ) < s_inv B_s := lt_of_lt_of_le (by norm_num) (hs B_s hB)
      have h2 : (1 : ℚ) / (((H B_s : ℚ) + 1) * s_inv B_s) ≤ 11 / ((H B_s : ℚ) + 1) := by rw [div_le_div_iff₀ (mul_pos hH_pos hs_pos) hH_pos]; nlinarith [hs B_s hB]
      exact le_trans h1 h2)
    hH (by norm_num) le_rfl h_trunc
end BealeCollatz.FejerTentDischarge
theorem beale_collatz_step9b_tent_free_closure
    (W_env R_trunc E_diag E_cross : ℕ → ℚ) (r k H : ℕ → ℕ) (s_inv : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, TrustedCore.collatzIter k x = 1))
    (h_shell_decomp : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s|)
    (hk : ∀ B_s : ℕ, 72 ≤ B_s → 44 ≤ k B_s)
    (h_diag_decomp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_diag B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ (r B_s) : ℕ) : ℝ) / 4))| + (((DiagonalShellClosure.loneWolfStep (k B_s)).1 + (DiagonalShellClosure.loneWolfStep (k B_s)).2 : ℚ) : ℝ))
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ W_env B_s + |R_trunc B_s|)
    (h_geom : ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ (1 : ℚ) / (((H B_s : ℚ) + 1) * s_inv B_s))
    (hH : ∀ B_s : ℕ, 72 ≤ B_s → 200 ≤ H B_s)
    (hs : ∀ B_s : ℕ, 72 ≤ B_s → 1 / 11 ≤ s_inv B_s)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    TrustedCore.GlobalConvergenceStatement := by
  refine global_collatz_convergence_of_fejer_weyl h_barina oddGhostSurvives not_oddGhostSurvives_descends
    (fun B_s hB => {
      mainTerm := (286 : ℚ) / 10 ^ 13
      errorTerm := (∑ x ∈ dyadicShell B_s, FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x)) - (286 : ℚ) / 10 ^ 13
      h_nonneg_main := by positivity
      h_majorant := by
        have hsum := rawSurvivorCount_le_weight_sum B_s oddGhostSurvives (fun x => FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x)) (fun x _ => FejerRationalPolynomial.fejerRatPoly_nonneg 200 (FejerShellClosure.driftPhase44Rat B_s x)) (fun x hx hsurv => one_le_fejerRatPoly200_of_oddGhostSurvives hB hx hsurv)
        linarith
    })
    (fun b => E_diag b + E_cross b) E_diag E_cross W_env R_trunc H 11
    (fun _ _ => le_rfl)
    (fun B_s hB => ?_)
    (fun _ _ => rfl)
    (fun B_s hB => DiagonalShellClosure.diagonal_shell_bound_of_partition (E_diag B_s) (r B_s) (k B_s) (hk B_s hB) (h_diag_decomp B_s hB))
    h_weyl
    (fun B_s hB => ?_)
    hH (by norm_num) le_rfl h_trunc
  · have h_upper := h_shell_decomp B_s hB
    have h_nonneg : 0 ≤ ∑ x ∈ dyadicShell B_s, FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) :=
      Finset.sum_nonneg fun x _ => FejerRationalPolynomial.fejerRatPoly_nonneg 200 (FejerShellClosure.driftPhase44Rat B_s x)
    have h_abs_nn : 0 ≤ |E_diag B_s + E_cross B_s| := abs_nonneg _
    rw [abs_sub_le_iff]
    constructor
    · linarith
    · linarith
  · have h1 := h_geom B_s hB
    have hH_pos : (0 : ℚ) < (H B_s : ℚ) + 1 := by positivity
    have hs_pos : (0 : ℚ) < s_inv B_s := lt_of_lt_of_le (by norm_num) (hs B_s hB)
    have h2 : (1 : ℚ) / (((H B_s : ℚ) + 1) * s_inv B_s) ≤ 11 / ((H B_s : ℚ) + 1) := by
      rw [div_le_div_iff₀ (mul_pos hH_pos hs_pos) hH_pos]
      nlinarith [hs B_s hB]
    exact le_trans h1 h2
end BealeCollatz.FejerTentDischarge
