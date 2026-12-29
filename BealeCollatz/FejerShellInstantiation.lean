import BealeCollatz.FejerShellBridge
namespace BealeCollatz.FejerShellInstantiation
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight BealeCollatz.FejerShellBridge
theorem fejer_shell_instantiation_closure (B_s : ℕ) (hB : 72 ≤ B_s) (w_rat : ℕ → ℕ → ℚ) (s_shift M_win : ℕ → ℝ) (E_diag E_cross : ℚ)
    (hM_pos : ∀ x ∈ dyadicShell B_s, 0 < M_win x)
    (h_win : ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → |s_shift x| ≤ M_win x / 2)
    (h_w_nonneg : ∀ x ∈ dyadicShell B_s, 0 ≤ w_rat B_s x)
    (h_w_tent : ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → 2 * (1 - |s_shift x| / M_win x) ≤ (w_rat B_s x : ℝ))
    (h_fourier_split : ∑ x ∈ dyadicShell B_s, w_rat B_s x ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag + E_cross|) :
    (∀ x ∈ dyadicShell B_s, oddGhostSurvives x → (1 : ℚ) ≤ w_rat B_s x) ∧
    |(∑ x ∈ dyadicShell B_s, w_rat B_s x) - (286 : ℚ) / 10 ^ 13| ≤ (240 : ℚ) / 2401 + 1 / 2000 + |E_diag + E_cross| :=
  fejer_shell_bridge_unconditional B_s hB w_rat s_shift M_win ((286 : ℚ) / 10 ^ 13) ((240 : ℚ) / 2401) ((1 : ℚ) / 2000) E_diag E_cross
    hM_pos h_win h_w_nonneg h_w_tent h_fourier_split (by positivity) le_rfl le_rfl le_rfl
end BealeCollatz.FejerShellInstantiation
