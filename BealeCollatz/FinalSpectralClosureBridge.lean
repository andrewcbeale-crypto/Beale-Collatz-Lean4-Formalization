import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import BealeCollatz.ZeroBaseFloorClosure
import BealeCollatz.WeylCarryGeometricBound

namespace BealeCollatz.FinalSpectralClosureBridge

open scoped BigOperators
open Real Complex BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteShellWeight BealeCollatz.ZeroBaseFloorClosure

def shellMarginResidual (w : ℕ → ℕ → ℚ) (E_low E_twin E_wolf E_cross : ℕ → ℚ) (B_s : ℕ) : ℚ :=
  (∑ x ∈ dyadicShell B_s, w B_s x) - (286 : ℚ) / 10 ^ 13 - E_low B_s - (E_twin B_s + E_wolf B_s) - E_cross B_s

lemma twin_pair_exp_avg_norm (θ Δθ : ℝ) :
    ‖(Complex.exp (2 * Real.pi * θ * Complex.I) + Complex.exp (2 * Real.pi * (θ + Δθ) * Complex.I)) / 2‖ =

      |Real.cos (Real.pi * Δθ)| := by
  have h1 : (Complex.exp (2 * Real.pi * θ * Complex.I) + Complex.exp (2 * Real.pi * (θ + Δθ) * Complex.I)) / 2 =
      Complex.exp (((Real.pi * (2 * θ + Δθ) : ℝ) : ℂ) * Complex.I) * (Real.cos (Real.pi * Δθ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, ← mul_div_assoc]; congr 1
    simp only [mul_add, ← Complex.exp_add]; rw [add_comm]; congr 1 <;> (congr 1; push_cast; ring)
  rw [h1, norm_mul, mul_comm, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem twin_pair_attenuation_le_cos_terminal (E_twin : ℕ → ℚ) (B_s m : ℕ) (θ Δθ : Fin m → ℝ) (t₀ : Fin m)
    (h_amp : (|E_twin B_s| : ℝ) ≤ ∏ t : Fin m,
      ‖(Complex.exp (2 * Real.pi * θ t * Complex.I) + Complex.exp (2 * Real.pi * (θ t + Δθ t) * Complex.I)) / 2‖)
    (h_term : Δθ t₀ = ((3 ^ B_s : ℕ) : ℝ) / 4) :
    (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))| := by
  have h_prod_eq : ∏ t : Fin m, ‖(Complex.exp (2 * Real.pi * θ t * Complex.I) + Complex.exp (2 * Real.pi * (θ t + Δθ t) * Complex.I)) / 2‖ =
      ∏ t : Fin m, |Real.cos (Real.pi * Δθ t)| := Finset.prod_congr rfl fun t _ => twin_pair_exp_avg_norm (θ t) (Δθ t)
  have h_single : ∏ t : Fin m, |Real.cos (Real.pi * Δθ t)| ≤ |Real.cos (Real.pi * Δθ t₀)| := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _))
  rw [h_prod_eq] at h_amp; rw [h_term] at h_single; exact le_trans h_amp h_single

theorem terminal_carry_quotient_eq_three_pow_div_four (B_s P_pref : ℕ) :
    ((3 ^ B_s * 2 ^ (P_pref + 1) : ℕ) : ℝ) / ((2 ^ (P_pref + 1 + 2) : ℕ) : ℝ) =
      ((3 ^ B_s : ℕ) : ℝ) / 4 := by
  push_cast
  have hpow : (2 : ℝ) ^ (P_pref + 1 + 2) = (2 : ℝ) ^ (P_pref + 1) * 4 := by ring
  rw [hpow]
  have hne : (2 : ℝ) ^ (P_pref + 1) ≠ 0 := by positivity
  field_simp [hne]

def commonShellBudgetLCM : ℕ := 48260100000000000000

theorem commonShellBudgetLCM_integer_numerator_lt :
    (286 * (commonShellBudgetLCM / 10 ^ 13) +
     240 * (commonShellBudgetLCM / 2401) +
     1 * (commonShellBudgetLCM / 2000) +
     840 * (commonShellBudgetLCM / 1000) +
     11 * (commonShellBudgetLCM / 201) +
     3 * (commonShellBudgetLCM / 1000)) < commonShellBudgetLCM := by
  unfold commonShellBudgetLCM; norm_num

theorem beale_collatz_uniform_zero_base_spectral_closure
    (w : ℕ → ℕ → ℚ) (E_low E_twin E_wolf E_cross s_inv : ℕ → ℚ) (m P_pref : ℕ → ℕ)
    (θ Δθ : ∀ B_s : ℕ, Fin (m B_s) → ℝ) (t₀ : ∀ B_s : ℕ, Fin (m B_s))
    (h_w_nonneg : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, 0 ≤ w B_s x)
    (h_w_surv : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, oddGhostSurvives x → (1 : ℚ) ≤ w B_s x)
    (h_decomp : ∀ B_s : ℕ, 2 ≤ B_s →

      |(∑ x ∈ dyadicShell B_s, w B_s x) - (286 : ℚ) / 10 ^ 13| ≤
        |E_low B_s| + |shellMarginResidual w E_low E_twin E_wolf E_cross B_s| + |E_twin B_s + E_wolf B_s + E_cross B_s|)
    (h_low : ∀ B_s : ℕ, 2 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401)
    (h_margin_res : ∀ B_s : ℕ, 2 ≤ B_s → |shellMarginResidual w E_low E_twin E_wolf E_cross B_s| ≤ (1 : ℚ) / 2000)
    (h_amp : ∀ B_s : ℕ, 2 ≤ B_s →
      (|E_twin B_s| : ℝ) ≤ ∏ t : Fin (m B_s),
        ‖(Complex.exp (2 * Real.pi * θ B_s t * Complex.I) +
          Complex.exp (2 * Real.pi * (θ B_s t + Δθ B_s t) * Complex.I)) / 2‖)
    (h_carry_shift : ∀ B_s : ℕ, 2 ≤ B_s →
      Δθ B_s (t₀ B_s) = ((3 ^ B_s * 2 ^ (P_pref B_s + 1) : ℕ) : ℝ) / ((2 ^ (P_pref B_s + 1 + 2) : ℕ) : ℝ))
    (h_twin_cos_rat : ∀ B_s : ℕ, 2 ≤ B_s →

      |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))| ≤ ((708 : ℚ) / 1000 : ℝ))
    (h_wolf : ∀ B_s : ℕ, 2 ≤ B_s → |E_wolf B_s| ≤ (3 : ℚ) / 1000)
    (h_weyl_geom : ∀ B_s : ℕ, 2 ≤ B_s →

      |E_cross B_s| ≤ (1 : ℚ) / (((200 : ℚ) + 1) * s_inv B_s) + (3 : ℚ) / 1000)
    (hs : ∀ B_s : ℕ, 2 ≤ B_s → (1 : ℚ) / 11 ≤ s_inv B_s) :
    GlobalConvergenceStatement := by
  refine ZeroBaseFloorClosure.beale_collatz_zero_base_floor_closure
    w (fun B_s => E_twin B_s + E_wolf B_s) E_cross h_w_nonneg h_w_surv ?_ ?_ ?_
  · intro B_s hB
    have hd := h_decomp B_s hB; have hl := h_low B_s hB; have hm := h_margin_res B_s hB
    have hassoc : E_twin B_s + E_wolf B_s + E_cross B_s = (E_twin B_s + E_wolf B_s) + E_cross B_s := by ring
    rw [hassoc] at hd; linarith
  · intro B_s hB
    have hcos : (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))| := by
      refine twin_pair_attenuation_le_cos_terminal E_twin B_s (m B_s) (θ B_s) (Δθ B_s) (t₀ B_s) (h_amp B_s hB) ?_
      rw [h_carry_shift B_s hB]; exact terminal_carry_quotient_eq_three_pow_div_four B_s (P_pref B_s)
    have htwin_q : |E_twin B_s| ≤ (708 : ℚ) / 1000 := by exact_mod_cast le_trans hcos (h_twin_cos_rat B_s hB)
    have htri := abs_add_le (E_twin B_s) (E_wolf B_s); have hw := h_wolf B_s hB; linarith
  · intro B_s hB
    have h1 := h_weyl_geom B_s hB
    have h2 := WeylCarryGeometricBound.weyl_geometric_shift_le_11_201 200 le_rfl (s_inv B_s) (hs B_s hB)
    linarith

abbrev beale_collatz_phaseD_spectral_carry_closure := @beale_collatz_uniform_zero_base_spectral_closure
end BealeCollatz.FinalSpectralClosureBridge
