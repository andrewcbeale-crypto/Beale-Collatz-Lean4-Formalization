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
