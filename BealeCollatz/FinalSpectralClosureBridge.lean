import BealeCollatz.ConcreteDiagonalWaveBounds
namespace BealeCollatz.FinalSpectralClosureBridge
open scoped BigOperators
open Real Complex BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.WeylBoundaryTruncation BealeCollatz.FourBandFourierIdentity BealeCollatz.ConcreteDiagonalWaveBounds
theorem terminal_carry_quotient_eq_three_pow_div_four (B_s P_pref : ℕ) : ((3 ^ B_s * 2 ^ (P_pref + 1) : ℕ) : ℝ) / ((2 ^ (P_pref + 1 + 2) : ℕ) : ℝ) = ((3 ^ B_s : ℕ) : ℝ) / 4 := by
  push_cast
  have hpow : (2 : ℝ) ^ (P_pref + 1 + 2) = (2 : ℝ) ^ (P_pref + 1) * 4 := by ring
  rw [hpow]
  have hne : (2 : ℝ) ^ (P_pref + 1) ≠ 0 := by positivity
  field_simp [hne]
theorem beale_collatz_phaseD_spectral_carry_closure (E_low E_twin E_wolf E_cross s_inv : ℕ → ℚ) (m P_pref : ℕ → ℕ) (θ Δθ : ∀ B_s : ℕ, Fin (m B_s) → ℝ) (t₀ : ∀ B_s : ℕ, Fin (m B_s)) (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, TrustedCore.collatzIter k x = 1)) (h_low : ∀ B_s : ℕ, 72 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401) (h_margin_res : ∀ B_s : ℕ, 72 ≤ B_s → |shellMarginResidual E_low E_twin E_wolf E_cross B_s| ≤ (1 : ℚ) / 2000) (h_amp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_twin B_s| : ℝ) ≤ ∏ t : Fin (m B_s), ‖(Complex.exp (2 * Real.pi * θ B_s t * Complex.I) + Complex.exp (2 * Real.pi * (θ B_s t + Δθ B_s t) * Complex.I)) / 2‖) (h_carry_shift : ∀ B_s : ℕ, 72 ≤ B_s → Δθ B_s (t₀ B_s) = ((3 ^ B_s * 2 ^ (P_pref B_s + 1) : ℕ) : ℝ) / ((2 ^ (P_pref B_s + 1 + 2) : ℕ) : ℝ)) (h_wolf : ∀ B_s : ℕ, 72 ≤ B_s → |E_wolf B_s| ≤ (DiagonalShellClosure.loneWolfStep 44).1 + (DiagonalShellClosure.loneWolfStep 44).2) (h_weyl_geom : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (1 : ℚ) / (((200 : ℚ) + 1) * s_inv B_s) + |weylBoundaryTrunc B_s|) (hs : ∀ B_s : ℕ, 72 ≤ B_s → (1 : ℚ) / 11 ≤ s_inv B_s) : GlobalConvergenceStatement := by
  refine beale_collatz_phaseC_twin_hypercube_closure E_low E_twin E_wolf E_cross m θ Δθ t₀ h_barina h_low h_margin_res h_amp (fun B_s hB => by rw [h_carry_shift B_s hB]; exact terminal_carry_quotient_eq_three_pow_div_four B_s (P_pref B_s)) h_wolf (fun B_s hB => ?_)
  have h1 := h_weyl_geom B_s hB; have h2 := WeylCarryGeometricBound.weyl_geometric_shift_le_11_201 200 le_rfl (s_inv B_s) (hs B_s hB); linarith
end BealeCollatz.FinalSpectralClosureBridge

section UniformZeroBaseLCMClosure

/-- Common LCM denominator for `10^13`, `2401`, `2000`, `201`, and `1000`. -/
def commonShellBudgetLCM : ℕ := 48260100000000000000

theorem commonShellBudgetLCM_numerators_lt :
    (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 +
      (840 : ℚ) / 1000 + (11 : ℚ) / 201 + (3 : ℚ) / 1000 < 1 := by
  norm_num

/-- Uniform `1 → ∞` (`2 ≤ B_s`) spectral carry closure with zero `BarinaBaseFloor` cutoff. -/
theorem beale_collatz_uniform_zero_base_spectral_closure
    (w : ℕ → ℕ → ℚ) (E_low E_twin E_wolf E_cross s_inv : ℕ → ℚ) (m P_pref : ℕ → ℕ)
    (θ Δθ : ∀ B_s : ℕ, Fin (m B_s) → ℝ) (t₀ : ∀ B_s : ℕ, Fin (m B_s))
    (h_w_nonneg : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, 0 ≤ w B_s x)
    (h_w_surv : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, oddGhostSurvives x → (1 : ℚ) ≤ w B_s x)
    (h_decomp : ∀ B_s : ℕ, 2 ≤ B_s →

      |(∑ x ∈ dyadicShell B_s, w B_s x) - (286 : ℚ) / 10 ^ 13| ≤
        |E_low B_s| + |shellMarginResidual E_low E_twin E_wolf E_cross B_s| + |E_twin B_s + E_wolf B_s + E_cross B_s|)
    (h_low : ∀ B_s : ℕ, 2 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401)
    (h_margin_res : ∀ B_s : ℕ, 2 ≤ B_s → |shellMarginResidual E_low E_twin E_wolf E_cross B_s| ≤ (1 : ℚ) / 2000)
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
    have hd := h_decomp B_s hB
    have hl := h_low B_s hB
    have hm := h_margin_res B_s hB
    have hassoc : E_twin B_s + E_wolf B_s + E_cross B_s = (E_twin B_s + E_wolf B_s) + E_cross B_s := by ring
    rw [hassoc] at hd
    linarith
  · intro B_s hB
    have hcos : (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))| := by
      refine twin_pair_attenuation_le_cos_terminal E_twin B_s (m B_s) (θ B_s) (Δθ B_s) (t₀ B_s) (h_amp B_s hB) ?_
      rw [h_carry_shift B_s hB]
      exact terminal_carry_quotient_eq_three_pow_div_four B_s (P_pref B_s)
    have htwin_r : (|E_twin B_s| : ℝ) ≤ ((708 : ℚ) / 1000 : ℝ) :=
      le_trans hcos (h_twin_cos_rat B_s hB)
    have htwin_q : |E_twin B_s| ≤ (708 : ℚ) / 1000 := by exact_mod_cast htwin_r
    have htri := abs_add_le (E_twin B_s) (E_wolf B_s)
    have hw := h_wolf B_s hB
    linarith
  · intro B_s hB
    have h1 := h_weyl_geom B_s hB
    have h2 := WeylCarryGeometricBound.weyl_geometric_shift_le_11_201 200 le_rfl (s_inv B_s) (hs B_s hB)
    linarith

end UniformZeroBaseLCMClosure
