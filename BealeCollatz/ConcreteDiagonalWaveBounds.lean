import BealeCollatz.FourBandFourierIdentity
namespace BealeCollatz.ConcreteDiagonalWaveBounds
open scoped BigOperators
open Real Complex BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight BealeCollatz.FejerRationalPolynomial BealeCollatz.FejerShellClosure BealeCollatz.WeylBoundaryTruncation BealeCollatz.FourBandFourierIdentity
lemma twin_pair_exp_avg_norm (θ Δθ : ℝ) : ‖(Complex.exp (2 * Real.pi * θ * Complex.I) + Complex.exp (2 * Real.pi * (θ + Δθ) * Complex.I)) / 2‖ = |Real.cos (Real.pi * Δθ)| := by
  have h1 : (Complex.exp (2 * Real.pi * θ * Complex.I) + Complex.exp (2 * Real.pi * (θ + Δθ) * Complex.I)) / 2 = Complex.exp (Real.pi * (2 * θ + Δθ) * Complex.I) * (Real.cos (Real.pi * Δθ) : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.cos]; push_cast; rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
  rw [h1, norm_mul, mul_comm, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
theorem twin_pair_attenuation_le_cos_terminal (E_twin : ℕ → ℚ) (B_s m : ℕ) (θ Δθ : Fin m → ℝ) (t₀ : Fin m) (h_amp : (|E_twin B_s| : ℝ) ≤ ∏ t : Fin m, ‖(Complex.exp (2 * Real.pi * θ t * Complex.I) + Complex.exp (2 * Real.pi * (θ t + Δθ t) * Complex.I)) / 2‖) (h_term : Δθ t₀ = ((3 ^ B_s : ℕ) : ℝ) / 4) : (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))| := by
  have h_prod_eq : ∏ t : Fin m, ‖(Complex.exp (2 * Real.pi * θ t * Complex.I) + Complex.exp (2 * Real.pi * (θ t + Δθ t) * Complex.I)) / 2‖ = ∏ t : Fin m, |Real.cos (Real.pi * Δθ t)| := Finset.prod_congr rfl fun t _ => twin_pair_exp_avg_norm (θ t) (Δθ t)
  have h_single : ∏ t : Fin m, |Real.cos (Real.pi * Δθ t)| ≤ |Real.cos (Real.pi * Δθ t₀)| := by
    calc ∏ t : Fin m, |Real.cos (Real.pi * Δθ t)| ≤ ∏ t ∈ ({t₀} : Finset (Fin m)), |Real.cos (Real.pi * Δθ t)| := Finset.prod_le_prod_of_subset_of_le_one' (Finset.subset_univ {t₀}) (fun t _ _ => Real.abs_cos_le_one _) (fun t _ => abs_nonneg _)
      _ = |Real.cos (Real.pi * Δθ t₀)| := Finset.prod_singleton _ _
  rw [h_prod_eq] at h_amp; rw [h_term] at h_single; exact le_trans h_amp h_single
theorem beale_collatz_phaseC_twin_hypercube_closure (E_low E_twin E_wolf E_cross : ℕ → ℚ) (m : ℕ → ℕ) (θ Δθ : ∀ B_s : ℕ, Fin (m B_s) → ℝ) (t₀ : ∀ B_s : ℕ, Fin (m B_s)) (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, TrustedCore.collatzIter k x = 1)) (h_low : ∀ B_s : ℕ, 72 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401) (h_margin_res : ∀ B_s : ℕ, 72 ≤ B_s → |shellMarginResidual E_low E_twin E_wolf E_cross B_s| ≤ (1 : ℚ) / 2000) (h_amp : ∀ B_s : ℕ, 72 ≤ B_s → (|E_twin B_s| : ℝ) ≤ ∏ t : Fin (m B_s), ‖(Complex.exp (2 * Real.pi * θ B_s t * Complex.I) + Complex.exp (2 * Real.pi * (θ B_s t + Δθ B_s t) * Complex.I)) / 2‖) (h_term : ∀ B_s : ℕ, 72 ≤ B_s → Δθ B_s (t₀ B_s) = ((3 ^ B_s : ℕ) : ℝ) / 4) (h_wolf : ∀ B_s : ℕ, 72 ≤ B_s → |E_wolf B_s| ≤ (DiagonalShellClosure.loneWolfStep 44).1 + (DiagonalShellClosure.loneWolfStep 44).2) (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |weylBoundaryTrunc B_s|) : GlobalConvergenceStatement :=
  beale_collatz_phaseB_four_band_eliminated_closure E_low E_twin E_wolf E_cross h_barina h_low h_margin_res (fun B_s hB => twin_pair_attenuation_le_cos_terminal E_twin B_s (m B_s) (θ B_s) (Δθ B_s) (t₀ B_s) (h_amp B_s hB) (h_term B_s hB)) h_wolf h_weyl
end BealeCollatz.ConcreteDiagonalWaveBounds
