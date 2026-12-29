import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace BealeCollatz.FejerSpectralSplit

open scoped BigOperators
open Complex Real

noncomputable def fejerKernel (H : ℕ) (θ : ℝ) : ℝ :=
  ((1 : ℝ) / (H : ℝ)) *
    ‖∑ m ∈ Finset.range H, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ^ 2

theorem fejerKernel_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejerKernel H θ := by
  unfold fejerKernel; positivity

theorem fejerKernel_at_zero (H : ℕ) (hH : 1 ≤ H) : fejerKernel H 0 = (H : ℝ) := by
  unfold fejerKernel
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  rw [Complex.norm_natCast, sq]
  have hH_ne : (H : ℝ) ≠ 0 := by positivity
  field_simp [hH_ne]

theorem fejerKernel_eq_double_cos_sum (H : ℕ) (θ : ℝ) :
    fejerKernel H θ =
      ((1 : ℝ) / (H : ℝ)) *
        ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H,
          Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
  unfold fejerKernel; congr 1
  have h_norm :
      ‖∑ m ∈ Finset.range H, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ^ 2 =
      ((star (∑ m ∈ Finset.range H, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))) *
        (∑ n ∈ Finset.range H, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [h_norm, star_sum, Finset.sum_mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl; intro m _; rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro n _
  have h_conj : star (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_conj]; simp [mul_comm, mul_left_comm]
  rw [h_conj, ← Complex.exp_add]
  have h_arg : -Complex.I * (m : ℂ) * (θ : ℂ) + Complex.I * (n : ℂ) * (θ : ℂ) =
      (((n : ℝ) - (m : ℝ)) * θ : ℝ) * Complex.I := by push_cast; ring
  rw [h_arg, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]; congr 1; ring

theorem fejerKernel_le_bandwidth (H : ℕ) (hH : 1 ≤ H) (θ : ℝ) : fejerKernel H θ ≤ (H : ℝ) := by
  rw [fejerKernel_eq_double_cos_sum]
  have h_sum_le : ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ) ≤ (H : ℝ) * (H : ℝ) := by
    calc ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ)
        ≤ ∑ _m ∈ Finset.range H, ∑ _n ∈ Finset.range H, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro m _; apply Finset.sum_le_sum; intro n _; exact Real.cos_le_one _
      _ = (H : ℝ) * (H : ℝ) := by simp [Finset.sum_const, Finset.card_range, mul_comm]
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  calc ((1 : ℝ) / (H : ℝ)) * ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ)
      ≤ ((1 : ℝ) / (H : ℝ)) * ((H : ℝ) * (H : ℝ)) := mul_le_mul_of_nonneg_left h_sum_le (by positivity)
    _ = (H : ℝ) := by have hH_ne : (H : ℝ) ≠ 0 := ne_of_gt hH_pos; field_simp [hH_ne]

theorem fejer_four_band_exact_partition {α : Type*}
    (A : Finset α) (w M f_zero f_low f_high f_trunc : α → ℝ)
    (h_pointwise : ∀ p ∈ A, w p * M p ≤ f_zero p + f_low p + f_high p + f_trunc p) :
    ∑ p ∈ A, w p * M p ≤
      (∑ p ∈ A, f_zero p) + (∑ p ∈ A, f_low p) +
      (∑ p ∈ A, f_high p) + (∑ p ∈ A, f_trunc p) := by
  calc
    ∑ p ∈ A, w p * M p
      ≤ ∑ p ∈ A, (f_zero p + f_low p + f_high p + f_trunc p) := Finset.sum_le_sum h_pointwise
    _ = (∑ p ∈ A, f_zero p) + (∑ p ∈ A, f_low p) +
        (∑ p ∈ A, f_high p) + (∑ p ∈ A, f_trunc p) := by simp only [Finset.sum_add_distrib]

theorem fejerKernel_diag_offdiag_split (H : ℕ) (hH : 1 ≤ H) (θ : ℝ) :
    fejerKernel H θ = 1 + ((1 : ℝ) / (H : ℝ)) * ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n), Real.cos (((m : ℝ) - (n : ℝ)) * θ) := by
  rw [fejerKernel_eq_double_cos_sum]
  have h_split : ∑ m ∈ Finset.range H, ∑ n ∈ Finset.range H, Real.cos (((m : ℝ) - (n : ℝ)) * θ) =
      (∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m = n), Real.cos (((m : ℝ) - (n : ℝ)) * θ)) +
      (∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n), Real.cos (((m : ℝ) - (n : ℝ)) * θ)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => (Finset.sum_filter_add_sum_filter_not (Finset.range H) (fun n => m = n) _).symm
  have h_diag : (∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m = n), Real.cos (((m : ℝ) - (n : ℝ)) * θ)) = (H : ℝ) := by
    have h_inner : ∀ m ∈ Finset.range H, (∑ n ∈ (Finset.range H).filter (fun n => m = n), Real.cos (((m : ℝ) - (n : ℝ)) * θ)) = 1 := by
      intro m hm; have h_eq : (Finset.range H).filter (fun n => m = n) = {m} := by ext n; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.2.symm, fun h => by subst h; exact ⟨hm, rfl⟩⟩
      rw [h_eq, Finset.sum_singleton]; simp
    rw [Finset.sum_congr rfl h_inner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [h_split, h_diag, mul_add]; have hH_ne : (H : ℝ) ≠ 0 := by positivity; congr 1; field_simp [hH_ne]
theorem fejer_shell_h_err_bound_of_spectral_bands (shellSum S_zero S_low S_margin E_diag E_cross : ℚ)
    (h_nonneg : 0 ≤ shellSum) (h_zero_lo : 0 ≤ S_zero) (h_zero_hi : S_zero ≤ (286 : ℚ) / 10 ^ 13)
    (h_upper : shellSum ≤ S_zero + S_low + S_margin + |E_diag + E_cross|) (h_low : S_low ≤ (240 : ℚ) / 2401) (h_margin : S_margin ≤ (1 : ℚ) / 2000) :
    |shellSum - (286 : ℚ) / 10 ^ 13| ≤ (240 : ℚ) / 2401 + 1 / 2000 + |E_diag + E_cross| := by
  rw [abs_le]; have h_abs_nonneg : 0 ≤ |E_diag + E_cross| := abs_nonneg _; constructor <;> linarith
end BealeCollatz.FejerSpectralSplit
