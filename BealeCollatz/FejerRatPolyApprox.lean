import BealeCollatz.RatCosTaylorError
import BealeCollatz.ConcreteFejerGhostBridge
namespace BealeCollatz.FejerRatPolyApprox
open scoped BigOperators
open BealeCollatz BealeCollatz.FejerRationalPolynomial BealeCollatz.ConcreteFejerGhostBridge
theorem abs_real_fejer_sub_rat_poly_le
    (H : ℕ) (hH : 1 ≤ H) (θ : ℚ) (ε : ℝ) (hε : 0 ≤ ε)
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
    · rw [max_eq_left hR, sub_zero, abs_of_nonneg hfk_nonneg]
      have h_sub : 0 ≤ ((2 : ℝ) / (H : ℝ)) * (1 + ((1 : ℝ) / (H : ℝ)) * S_real) - R_val := by linarith
      rw [abs_of_nonneg h_sub]; linarith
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
      _ = ((H * (H - 1) : ℕ) : ℝ) * ε := by
          have h_card : ∀ m ∈ Finset.range H, ((Finset.range H).filter (fun n => m ≠ n)).card = H - 1 := by
            intro m hm
            have hm_lt : m < H := Finset.mem_range.mp hm
            have h_eq : (Finset.range H).filter (fun n => m ≠ n) = (Finset.range H).erase m := by
              ext n; simp [ne_comm]
            rw [h_eq, Finset.card_erase_of_mem hm, Finset.card_range]
          simp only [Finset.sum_const, nsmul_eq_mul]
          have h_inner : ∑ m ∈ Finset.range H, (((Finset.range H).filter (fun n => m ≠ n)).card : ℝ) * ε =
              ∑ m ∈ Finset.range H, ((H - 1 : ℕ) : ℝ) * ε := by
            refine Finset.sum_congr rfl fun m hm => by rw [h_card m hm]
          rw [h_inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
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
