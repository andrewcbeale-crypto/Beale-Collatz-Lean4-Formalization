import BealeCollatz.FejerShellInstantiation
namespace BealeCollatz.FejerRationalPolynomial
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight BealeCollatz.FejerMidpoint BealeCollatz.FejerSpectralSplit BealeCollatz.FejerShellInstantiation
def ratCosTaylor16 (t : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 9, ((-1 : ℚ) ^ k * t ^ (2 * k)) / (Nat.factorial (2 * k) : ℚ)
def fejerRatPoly (H : ℕ) (θ : ℚ) : ℚ :=
  max 0 ((2 : ℚ) / (H : ℚ) * (1 + ((1 : ℚ) / (H : ℚ)) *
    ∑ m ∈ Finset.range H, ∑ n ∈ (Finset.range H).filter (fun n => m ≠ n), ratCosTaylor16 (((m : ℚ) - (n : ℚ)) * θ)))
theorem fejerRatPoly_nonneg (H : ℕ) (θ : ℚ) : 0 ≤ fejerRatPoly H θ := le_max_left 0 _
theorem fejerRatPoly_tent_ge_one (H : ℕ) (θ : ℚ) (s M : ℝ) (hM : 0 < M) (hs : |s| ≤ M / 2)
    (htent : 2 * (1 - |s| / M) ≤ (fejerRatPoly H θ : ℝ)) : (1 : ℚ) ≤ fejerRatPoly H θ := by
  have h1 : (1 : ℝ) ≤ (fejerRatPoly H θ : ℝ) := le_trans (midpoint_fejer_pointwise hM hs) htent
  exact_mod_cast h1
theorem fejer_rational_polynomial_shell_closure
    (B_s H : ℕ) (hB : 72 ≤ B_s) (θ_rat : ℕ → ℕ → ℚ) (s_shift M_win : ℕ → ℝ)
    (S_zero S_low S_margin E_diag E_cross : ℚ)
    (hM_pos : ∀ x ∈ dyadicShell B_s, 0 < M_win x)
    (h_win : ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → |s_shift x| ≤ M_win x / 2)
    (h_w_tent : ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → 2 * (1 - |s_shift x| / M_win x) ≤ (fejerRatPoly H (θ_rat B_s x) : ℝ))
    (h_diag_mode : S_zero ≤ (286 : ℚ) / 10 ^ 13)
    (h_low_modes : S_low ≤ (240 : ℚ) / 2401)
    (h_margin_taylor : S_margin ≤ (1 : ℚ) / 2000)
    (h_shell_decomp : ∑ x ∈ dyadicShell B_s, fejerRatPoly H (θ_rat B_s x) ≤ S_zero + S_low + S_margin + |E_diag + E_cross|) :
    (∀ x ∈ dyadicShell B_s, oddGhostSurvives x → (1 : ℚ) ≤ fejerRatPoly H (θ_rat B_s x)) ∧
    |(∑ x ∈ dyadicShell B_s, fejerRatPoly H (θ_rat B_s x)) - (286 : ℚ) / 10 ^ 13| ≤ (240 : ℚ) / 2401 + 1 / 2000 + |E_diag + E_cross| := by
  refine fejer_shell_instantiation_closure B_s hB (fun b x => fejerRatPoly H (θ_rat b x)) s_shift M_win E_diag E_cross
    hM_pos h_win (fun x _ => fejerRatPoly_nonneg H (θ_rat B_s x)) h_w_tent ?_
  linarith
end BealeCollatz.FejerRationalPolynomial
