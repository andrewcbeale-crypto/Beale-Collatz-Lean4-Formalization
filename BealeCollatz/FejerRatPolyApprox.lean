import BealeCollatz.RatCosTaylorError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
namespace BealeCollatz.FejerRatPolyApprox
open scoped BigOperators
open BealeCollatz.FejerRationalPolynomial
noncomputable def fejerKernel (H : ℕ) (θ : ℝ) : ℝ :=
  1 + ((1 : ℝ) / (H : ℝ)) *
    ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
      Real.cos (((m : ℝ) - (n : ℝ)) * θ)
lemma fejerKernel_diag_offdiag_split (H : ℕ) (_hH : 1 ≤ H) (θ : ℝ) :
    fejerKernel H θ = 1 + ((1 : ℝ) / (H : ℝ)) *
      ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
        Real.cos (((m : ℝ) - (n : ℝ)) * θ) := rfl
lemma fejerKernel_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejerKernel H θ := by
  by_cases hH0 : H = 0
  · subst hH0; simp [fejerKernel]
  · have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
    have hnorm : 0 ≤ Complex.normSq (∑ m ∈ Finset.range H, Complex.exp (Complex.I * ((m : ℝ) * θ))) :=
      Complex.normSq_nonneg _
    have h_expand : Complex.normSq (∑ m ∈ Finset.range H, Complex.exp (Complex.I * ((m : ℝ) * θ))) =
        (H : ℝ) + ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
          Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
      have h_c := @Complex.normSq_eq_conj_mul_self (∑ m ∈ Finset.range H, Complex.exp (Complex.I * ((m : ℝ) * θ)))
      have h_re := congrArg Complex.re h_c
      simp only [Complex.ofReal_re] at h_re
      rw [h_re]
      have hconj : starRingEnd ℂ (∑ m ∈ Finset.range H, Complex.exp (Complex.I * ((m : ℝ) * θ))) =
          ∑ n ∈ Finset.range H, Complex.exp (-Complex.I * ((n : ℝ) * θ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal, mul_comm]
      rw [hconj, mul_comm, Finset.sum_mul]
      have hdouble : (∑ m ∈ Finset.range H,
          Complex.exp (Complex.I * ((m : ℝ) * θ)) *
            ∑ n ∈ Finset.range H, Complex.exp (-Complex.I * ((n : ℝ) * θ))).re =
          ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
        simp only [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        rw [← Complex.exp_add]
        have harg : Complex.I * ((m : ℝ) * θ) + -Complex.I * ((n : ℝ) * θ) =
            (((m : ℝ) - (n : ℝ)) * θ : ℝ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_left_eq_self]; exact Complex.sin_ofReal_im _
      rw [hdouble]
      have hsplit : ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ) =
          (∑ m ∈ Finset.range H, Real.cos (((m : ℝ) - (m : ℝ)) * θ)) +
          ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
            Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h_erase : Finset.range H = insert m ((Finset.range H).filter (fun n => m ≠ n)) := by
          have h_eq : (Finset.range H).filter (fun n => m ≠ n) = (Finset.range H).erase m := by
            ext n; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
          rw [h_eq, Finset.insert_erase hm]
        have h_not_mem : m ∉ (Finset.range H).filter (fun n => m ≠ n) := by simp
        conv_lhs => rw [h_erase]
        rw [Finset.sum_insert h_not_mem]
      rw [hsplit]
      simp [Finset.sum_const, nsmul_eq_mul]
    unfold fejerKernel
    rw [h_expand] at hnorm
    have hdiv : 0 ≤ ((H : ℝ) + ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
        Real.cos (((m : ℝ) - (n : ℝ)) * θ)) / (H : ℝ) := div_nonneg hnorm (le_of_lt hH_pos)
    have heq : 1 + ((1 : ℝ) / (H : ℝ)) *
        ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
          Real.cos (((m : ℝ) - (n : ℝ)) * θ) =
        ((H : ℝ) + ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
          Real.cos (((m : ℝ) - (n : ℝ)) * θ)) / (H : ℝ) := by
      field_simp [ne_of_gt hH_pos]; congr 1; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_; congr 1; ring
    linarith
theorem abs_real_fejer_sub_rat_poly_le
    (H : ℕ) (hH : 1 ≤ H) (θ : ℚ) (ε : ℝ) (_hε : 0 ≤ ε)
    (hcos : ∀ m ∈ Finset.range H, ∀ n ∈ (Finset.range H).filter (fun n => m ≠ n),
      |Real.cos (((m : ℝ) - (n : ℝ)) * (θ : ℝ)) - (ratCosTaylor16 (((m : ℚ) - (n : ℚ)) * θ) : ℝ)| ≤ ε) :
    |((2 : ℝ) / (H : ℝ)) * fejerKernel H (θ : ℝ) - (fejerRatPoly H θ : ℝ)| ≤
      ((2 : ℝ) / (H : ℝ)) * ((1 : ℝ) / (H : ℝ)) * ((H * (H - 1) : ℕ) : ℝ) * ε := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfk_nonneg : 0 ≤ ((2 : ℝ) / (H : ℝ)) * fejerKernel H (θ : ℝ) := by
    have := fejerKernel_nonneg H (θ : ℝ); positivity
  unfold fejerRatPoly
  rw [fejerKernel_diag_offdiag_split H hH (θ : ℝ)]
  set S_real : ℝ := ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
    Real.cos (((m : ℝ) - (n : ℝ)) * (θ : ℝ))
  set S_rat : ℚ := ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
    ratCosTaylor16 (((m : ℚ) - (n : ℚ)) * θ)
  set R_val : ℝ := ((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * (S_rat : ℝ))
  have h_cast : ((max (0 : ℚ) ((2 : ℚ) / (H : ℚ) * (1 + ((1 : ℚ) / (H : ℚ)) * S_rat)) : ℚ) : ℝ) = max 0 R_val := by
    simp only [R_val]; push_cast; rfl
  rw [h_cast]
  have h_max_dist : |((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * S_real) - max 0 R_val| ≤
      |((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * S_real) - R_val| := by
    rcases le_total R_val 0 with hR | hR
    · rw [max_eq_left hR, sub_zero]
      have hfk_nonneg' : 0 ≤ ((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * S_real) := by
        simpa [fejerKernel_diag_offdiag_split H hH (θ : ℝ)] using hfk_nonneg
      have h_sub : 0 ≤ ((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * S_real) - R_val := by linarith
      rw [abs_of_nonneg hfk_nonneg', abs_of_nonneg h_sub]; linarith
    · rw [max_eq_right hR]
  have h_diff : ((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * S_real) - R_val =
      ((2 : ℝ) / (H : ℝ)) * ((1 : ℝ) / (H : ℝ)) * (S_real - (S_rat : ℝ)) := by
    dsimp [R_val]; ring
  have h_sum_diff : |S_real - (S_rat : ℝ)| ≤ ((H * (H - 1) : ℕ) : ℝ) * ε := by
    dsimp [S_real, S_rat]
    push_cast
    rw [← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.range H, (∑ n ∈ (Finset.range H).filter (fun n => m ≠ n), Real.cos (((m : ℝ) - (n : ℝ)) * (θ : ℝ)) -
          ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n), (ratCosTaylor16 (((m : ℚ) - (n : ℚ)) * θ) : ℝ))|
      _ ≤ ∑ m ∈ Finset.range H, |∑ n ∈ (Finset.range H).filter (fun n => m ≠ n), Real.cos (((m : ℝ) - (n : ℝ)) * (θ : ℝ)) -
          ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n), (ratCosTaylor16 (((m : ℚ) - (n : ℚ)) * θ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n),
          |Real.cos (((m : ℝ) - (n : ℝ)) * (θ : ℝ)) - (ratCosTaylor16 (((m : ℚ) - (n : ℚ)) * θ) : ℝ)| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n), ε := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hcos m hm n hn
      _ = (H : ℝ) * ((H - 1 : ℕ) : ℝ) * ε := by
          have h_card : ∀ m ∈ Finset.range H, ((Finset.range H).filter (fun n => m ≠ n)).card = H - 1 := by
            intro m hm
            have h_eq : (Finset.range H).filter (fun n => m ≠ n) = (Finset.range H).erase m := by
              ext n; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
            rw [h_eq, Finset.card_erase_of_mem hm, Finset.card_range]
          simp only [Finset.sum_const, nsmul_eq_mul]
          have h_inner : ∑ m ∈ Finset.range H, (((Finset.range H).filter (fun n => m ≠ n)).card : ℝ) * ε =
              ∑ m ∈ Finset.range H, ((H - 1 : ℕ) : ℝ) * ε := by
            refine Finset.sum_congr rfl fun m hm => by rw [h_card m hm]
          rw [h_inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  calc |((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * S_real) - max 0 R_val|
    _ ≤ |((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * S_real) - R_val| := h_max_dist
    _ = |((2 : ℝ) / (H : ℝ)) * ((1 : ℝ) / (H : ℝ)) * (S_real - (S_rat : ℝ))| := by rw [h_diff]
    _ = ((2 : ℝ) / (H : ℝ)) * ((1 : ℝ) / (H : ℝ)) * |S_real - (S_rat : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
    _ ≤ ((2 : ℝ) / (H : ℝ)) * ((1 : ℝ) / (H : ℝ)) * (((H * (H - 1) : ℕ) : ℝ) * ε) := by
        exact mul_le_mul_of_nonneg_left h_sum_diff (by positivity)
    _ = ((2 : ℝ) / (H : ℝ)) * ((1 : ℝ) / (H : ℝ)) * ((H * (H - 1) : ℕ) : ℝ) * ε := by ring
theorem fejer200_real_sub_rat_poly_lt_margin
    (θ : ℚ)
    (hcos : ∀ m ∈ Finset.range 200, ∀ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
      |Real.cos (((m : ℝ) - (n : ℝ)) * (θ : ℝ)) - (ratCosTaylor16 (((m : ℚ) - (n : ℚ)) * θ) : ℝ)| ≤ (1 : ℝ) / 10 ^ 15) :
    |((2 : ℝ) / 200) * fejerKernel 200 (θ : ℝ) - (fejerRatPoly 200 θ : ℝ)| < (1 : ℝ) / 2000 := by
  have h := abs_real_fejer_sub_rat_poly_le 200 (by norm_num) θ ((1 : ℝ) / 10 ^ 15) (by positivity) hcos
  norm_num at h ⊢
  linarith
end BealeCollatz.FejerRatPolyApprox
