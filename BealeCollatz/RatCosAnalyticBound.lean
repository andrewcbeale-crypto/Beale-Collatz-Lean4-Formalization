import BealeCollatz.FejerRatPolyApprox
import Mathlib.Analysis.Calculus.Taylor
import BealeCollatz.FejerShellClosure
namespace BealeCollatz.RatCosAnalyticBound
open BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerRatPolyApprox BealeCollatz.FejerShellClosure
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
theorem iteratedDeriv_cos_even (k : ℕ) : iteratedDeriv (2 * k) Real.cos = fun x => (-1 : ℝ) ^ k * Real.cos x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h1, iteratedDeriv_succ, iteratedDeriv_succ, ih]
    ext x
    have hd1 : deriv (fun y => (-1 : ℝ) ^ k * Real.cos y) x = (-1 : ℝ) ^ k * (-Real.sin x) := by
      simpa using (HasDerivAt.const_mul ((-1 : ℝ) ^ k) (Real.hasDerivAt_cos x)).deriv
    have hfn : deriv (fun y => (-1 : ℝ) ^ k * Real.cos y) = fun y => -((-1 : ℝ) ^ k * Real.sin y) := by
      ext y; have := (HasDerivAt.const_mul ((-1 : ℝ) ^ k) (Real.hasDerivAt_cos y)).deriv; linarith
    rw [hfn]
    have hd2 : deriv (fun y => -((-1 : ℝ) ^ k * Real.sin y)) x = -((-1 : ℝ) ^ k * Real.cos x) := by
      simpa using ((HasDerivAt.const_mul ((-1 : ℝ) ^ k) (Real.hasDerivAt_sin x)).neg).deriv
    rw [hd2, pow_succ]; ring
theorem iteratedDeriv_cos_odd (k : ℕ) : iteratedDeriv (2 * k + 1) Real.cos = fun x => -((-1 : ℝ) ^ k * Real.sin x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_cos_even]
  ext y
  have := (HasDerivAt.const_mul ((-1 : ℝ) ^ k) (Real.hasDerivAt_cos y)).deriv
  linarith
theorem taylorWithinEval_cos_17 (x : ℝ) :
    taylorWithinEval Real.cos 17 Set.univ 0 x = ∑ k ∈ Finset.range 9, ((-1 : ℝ) ^ k * x ^ (2 * k)) / (Nat.factorial (2 * k) : ℝ) := by
  rw [taylor_within_apply]
  have hsplit : Finset.range 18 = (Finset.range 9).image (fun k => 2 * k) ∪ (Finset.range 9).image (fun k => 2 * k + 1) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hm
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; exact ⟨k, by omega, by ring⟩
      · right; exact ⟨k, by omega, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range 9).image (fun k => 2 * k)) ((Finset.range 9).image (fun k => 2 * k + 1)) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_image]; rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩; omega
  have h18 : 17 + 1 = 18 := rfl
  rw [h18, hsplit, Finset.sum_union hdisj]
  rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_image (fun a _ b _ h => by omega)]
  have hodd : ∑ k ∈ Finset.range 9, ((Nat.factorial (2 * k + 1) : ℝ)⁻¹ • iteratedDerivWithin (2 * k + 1) Real.cos Set.univ 0) * (x - 0) ^ (2 * k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [iteratedDerivWithin_univ, iteratedDeriv_cos_odd]
    simp
  have hodd' : ∑ k ∈ Finset.range 9,
      ((↑(2 * k + 1).factorial)⁻¹ * (x - 0) ^ (2 * k + 1)) *
        iteratedDerivWithin (2 * k + 1) Real.cos Set.univ 0 = 0 :=
    (Finset.sum_congr rfl fun k _ => by simp only [sub_zero, mul_assoc, mul_comm]; exact (mul_assoc (x ^ (k * 2 + 1)) _ _).symm).trans hodd
  calc (∑ x_1 ∈ Finset.range 9,
        ((↑(2 * x_1).factorial)⁻¹ * (x - 0) ^ (2 * x_1)) *
          iteratedDerivWithin (2 * x_1) Real.cos Set.univ 0) +
      (∑ x_1 ∈ Finset.range 9,
        ((↑(2 * x_1 + 1).factorial)⁻¹ * (x - 0) ^ (2 * x_1 + 1)) *
          iteratedDerivWithin (2 * x_1 + 1) Real.cos Set.univ 0)
    _ = (∑ k ∈ Finset.range 9, (-1 : ℝ) ^ k * x ^ (2 * k) / ↑(2 * k).factorial) + 0 := by
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) hodd'
        rw [iteratedDerivWithin_univ, iteratedDeriv_cos_even]
        simp [sub_zero, div_eq_inv_mul, mul_comm, mul_left_comm]; ring
    _ = ∑ k ∈ Finset.range 9, (-1 : ℝ) ^ k * x ^ (2 * k) / ↑(2 * k).factorial := add_zero _

theorem ratCosTaylor16_neg (t : ℚ) : ratCosTaylor16 (-t) = ratCosTaylor16 t := by
  unfold ratCosTaylor16
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [pow_mul]

set_option maxHeartbeats 800000 in
theorem abs_cos_sub_ratCosTaylor16_le (t : ℚ) (ht : |(t : ℝ)| ≤ 1) :

    |Real.cos (t : ℝ) - (ratCosTaylor16 t : ℝ)| ≤ (1 : ℝ) / 10 ^ 15 := by
  wlog ht_nonneg : 0 ≤ t generalizing t
  · have h_neg : 0 ≤ -t := by linarith [not_le.mp ht_nonneg]
    have h_abs_neg : |((-t : ℚ) : ℝ)| ≤ 1 := by push_cast; rwa [abs_neg]
    have h_res := this (-t) h_abs_neg h_neg
    have h_cos : Real.cos ((-t : ℚ) : ℝ) = Real.cos (t : ℝ) := by push_cast; exact Real.cos_neg _
    rw [h_cos, ratCosTaylor16_neg] at h_res
    exact h_res
  rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos_q
  · have h0 : (ratCosTaylor16 0 : ℝ) = 1 := by
      norm_num [ratCosTaylor16, Finset.sum_range_succ]
    rw [Rat.cast_zero, Real.cos_zero, h0, sub_self, abs_zero]
    norm_num
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Rat.cast_pos.mpr ht_pos_q
    unfold ratCosTaylor16
    push_cast
    rw [← taylorWithinEval_cos_17]
    obtain ⟨x', _, hx'_bound⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 17)
      (f := Real.cos) (x := (t : ℝ)) (x₀ := 0) ht_pos
      Real.contDiff_cos.contDiffOn
    have h_tw_eq : taylorWithin Real.cos 17 (Set.Icc 0 (t : ℝ)) 0 =
        taylorWithin Real.cos 17 Set.univ 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : iteratedDerivWithin k Real.cos (Set.Icc 0 (t : ℝ)) 0 =
          iteratedDerivWithin k Real.cos Set.univ 0 := by
        rw [iteratedDerivWithin_univ]
        exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht_pos)
          Real.contDiff_cos.contDiffAt (Set.left_mem_Icc.mpr ht_pos.le)
      exact congrArg
        (fun c => PolynomialModule.comp (Polynomial.X - Polynomial.C 0)
          (PolynomialModule.single ℝ k (((k.factorial : ℝ)⁻¹) • c))) hk
    have h_eq_univ : taylorWithinEval Real.cos 17 (Set.Icc 0 (t : ℝ)) 0 (t : ℝ) =
        taylorWithinEval Real.cos 17 Set.univ 0 (t : ℝ) :=
      congrArg (PolynomialModule.eval (t : ℝ)) h_tw_eq
    have h_deriv : |iteratedDeriv (17 + 1) Real.cos x'| ≤ 1 := by
      have h18 : 17 + 1 = 2 * 9 := by norm_num
      rw [h18, iteratedDeriv_cos_even]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact Real.abs_cos_le_one x'
    have h_num : |iteratedDeriv (17 + 1) Real.cos x'| * |(t : ℝ) - 0| ^ (17 + 1) ≤ 1 := by
      rw [sub_zero]
      calc |iteratedDeriv (17 + 1) Real.cos x'| * |(t : ℝ)| ^ 18
        _ ≤ 1 * 1 := mul_le_mul h_deriv (pow_le_one₀ (abs_nonneg _) ht) (pow_nonneg (abs_nonneg _) 18) zero_le_one
        _ = 1 := by norm_num
    have h_fac : (0 : ℝ) < (Nat.factorial (17 + 1) : ℝ) := by positivity
    calc |Real.cos (t : ℝ) - taylorWithinEval Real.cos 17 Set.univ 0 (t : ℝ)|
      _ = |Real.cos (t : ℝ) - taylorWithinEval Real.cos 17 (Set.Icc 0 (t : ℝ)) 0 (t : ℝ)| := by rw [h_eq_univ]
      _ = |iteratedDeriv (17 + 1) Real.cos x' * ((t : ℝ) - 0) ^ (17 + 1) / (Nat.factorial (17 + 1) : ℝ)| := congrArg abs hx'_bound
      _ = |iteratedDeriv (17 + 1) Real.cos x'| * |(t : ℝ) - 0| ^ (17 + 1) / (Nat.factorial (17 + 1) : ℝ) := by
          rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
      _ ≤ 1 / (Nat.factorial 18 : ℝ) := div_le_div_of_nonneg_right h_num h_fac.le
      _ ≤ (1 : ℝ) / 10 ^ 15 := by norm_num [Nat.factorial]

theorem passes44_cumNu2_le_70 {B_s x : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hpass : passes44StepCeiling x = true) : cumNu2 x 44 ≤ 70 := by
  have hx_low : 2 ^ 71 ≤ x := by
    have hmem := (Finset.mem_Ico.mp hx).1
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hmem
  unfold passes44StepCeiling at hpass
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpass
  have h_ineq := hpass.2
  by_contra h_gt
  push_neg at h_gt
  have h_pow : 2 ^ 71 ≤ 2 ^ cumNu2 x 44 := Nat.pow_le_pow_right (by norm_num) h_gt
  have h_x_sub : x ≤ 2 * (x - (3 ^ 44 - 1)) := by omega
  have h_c1 : 3 ^ 44 * x < (x - (3 ^ 44 - 1)) * 2 ^ 71 := by
    calc 3 ^ 44 * x ≤ 3 ^ 44 * (2 * (x - (3 ^ 44 - 1))) := Nat.mul_le_mul_left _ h_x_sub
      _ = (x - (3 ^ 44 - 1)) * (2 * 3 ^ 44) := by ring
      _ < (x - (3 ^ 44 - 1)) * 2 ^ 71 := Nat.mul_lt_mul_of_pos_left (by norm_num) (by omega)
  have h_c2 : (x - (3 ^ 44 - 1)) * 2 ^ 71 ≤ (x - (3 ^ 44 - 1)) * 2 ^ cumNu2 x 44 :=
    Nat.mul_le_mul_left _ h_pow
  omega
theorem driftPhase44_offdiag_abs_le_one {B_s x m n : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hpass : passes44StepCeiling x = true) (hm : m < 200) (hn : n < 200) :
    |(((m : ℚ) - (n : ℚ)) * driftPhase44Rat B_s x : ℝ)| ≤ 1 := by
  have h_nu := passes44_cumNu2_le_70 hB hx hpass
  have h_nu_real : (cumNu2 x 44 : ℝ) ≤ 70 := Nat.cast_le.mpr h_nu
  have h_nu_nonneg : (0 : ℝ) ≤ (cumNu2 x 44 : ℝ) := Nat.cast_nonneg _
  have hB_real : (72 : ℝ) ≤ (B_s : ℝ) := Nat.cast_le.mpr hB
  have hm_real : (0 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 199 := ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : m ≤ 199)⟩
  have hn_real : (0 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 199 := ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : n ≤ 199)⟩
  unfold driftPhase44Rat log2_3_rat
  push_cast
  rw [abs_mul, abs_div]
  have h_den : (0 : ℝ) < 200 * (B_s : ℝ) + 1 := by linarith
  rw [abs_of_pos h_den]
  have h_mn : |(m : ℝ) - (n : ℝ)| ≤ 199 := by rw [abs_le]; constructor <;> linarith
  have h_num : |44 * ((1584962500721156 : ℝ) / 10 ^ 15) - (cumNu2 x 44 : ℝ)| ≤ 70 := by
    rw [abs_le]; constructor <;> linarith
  have h_prod : |(m : ℝ) - (n : ℝ)| * |44 * ((1584962500721156 : ℝ) / 10 ^ 15) - (cumNu2 x 44 : ℝ)| ≤ 199 * 70 := by
    exact mul_le_mul h_mn h_num (abs_nonneg _) (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ h_den]
  linarith
theorem fejer200_driftPhase44_real_sub_rat_lt_margin {B_s x : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hpass : passes44StepCeiling x = true) :
    |((2 : ℝ) / 200) * fejerKernel 200 (driftPhase44Rat B_s x : ℝ) - (fejerRatPoly 200 (driftPhase44Rat B_s x) : ℝ)| < (1 : ℝ) / 2000 := by
  apply fejer200_real_sub_rat_poly_lt_margin (driftPhase44Rat B_s x)
  intro m hm n hn
  have hm' : m < 200 := Finset.mem_range.mp hm
  have hn' : n < 200 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have h_abs := driftPhase44_offdiag_abs_le_one hB hx hpass hm' hn'
  have h_cast : (((m : ℝ) - (n : ℝ)) * (driftPhase44Rat B_s x : ℝ)) = ((((m : ℚ) - (n : ℚ)) * driftPhase44Rat B_s x : ℚ) : ℝ) := by
    push_cast; ring
  rw [h_cast]
  exact abs_cos_sub_ratCosTaylor16_le _ (by exact_mod_cast h_abs)
end BealeCollatz.RatCosAnalyticBound
