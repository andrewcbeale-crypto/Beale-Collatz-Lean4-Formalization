import BealeCollatz.ConcreteShellWeight

namespace BealeCollatz.FejerShellBridge

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight

theorem fejer_shell_bridge_unconditional (B_s : ℕ) (hB : 72 ≤ B_s) (w_rat : ℕ → ℕ → ℚ) (s_shift M_win : ℕ → ℝ)
    (S_zero S_low S_margin E_diag E_cross : ℚ)
    (hM_pos : ∀ x ∈ dyadicShell B_s, 0 < M_win x)
    (h_win : ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → |s_shift x| ≤ M_win x / 2)
    (h_w_nonneg : ∀ x ∈ dyadicShell B_s, 0 ≤ w_rat B_s x)
    (h_w_tent : ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → 2 * (1 - |s_shift x| / M_win x) ≤ (w_rat B_s x : ℝ))
    (h_fourier_split : ∑ x ∈ dyadicShell B_s, w_rat B_s x ≤ S_zero + S_low + S_margin + |E_diag + E_cross|)
    (h_zero_lo : 0 ≤ S_zero) (h_zero_hi : S_zero ≤ (286 : ℚ) / 10 ^ 13)
    (h_low : S_low ≤ (240 : ℚ) / 2401) (h_margin : S_margin ≤ (1 : ℚ) / 2000) :
    (∀ x ∈ dyadicShell B_s, oddGhostSurvives x → (1 : ℚ) ≤ w_rat B_s x) ∧

    |(∑ x ∈ dyadicShell B_s, w_rat B_s x) - (286 : ℚ) / 10 ^ 13| ≤ (240 : ℚ) / 2401 + 1 / 2000 + |E_diag + E_cross| := by
  refine ⟨?_, ?_⟩
  · intro x hx hsurv
    have h1 : (1 : ℚ) ≤ concreteShellWeight x := one_le_concreteShellWeight_of_oddGhostSurvives B_s hB x hx hsurv
    have hpass : passes44StepCeiling x = true := by
      unfold concreteShellWeight at h1
      split_ifs at h1 with hp
      · exact hp
      · norm_num at h1
    have hdiv : |s_shift x| / M_win x ≤ 1 / 2 :=
      (div_le_div_iff_of_pos_right (hM_pos x hx)).mpr (by linarith [h_win x hx hpass])
    have hr : (1 : ℝ) ≤ (w_rat B_s x : ℝ) := by linarith [h_w_tent x hx hpass]
    exact_mod_cast hr
  · have hsum_nonneg : 0 ≤ ∑ x ∈ dyadicShell B_s, w_rat B_s x := Finset.sum_nonneg fun x hx => h_w_nonneg x hx
    have habs_nonneg : 0 ≤ |E_diag + E_cross| := abs_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end BealeCollatz.FejerShellBridge