import BealeCollatz.Theorem115a
import BealeCollatz.ZeroBaseFloorClosure
namespace BealeCollatz.TwoAdicShellPeriodicity
open scoped BigOperators
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight
open BealeCollatz.ZeroBaseFloorClosure
theorem cumNu2_44_eq_of_mod_2_pow_71 {x r : ℕ} (hr : Odd r) (hnu : cumNu2 r 44 ≤ 70)
    (h_cong : x % 2 ^ 71 = r % 2 ^ 71) :
    cumNu2 x 44 = cumNu2 r 44 := by
  have h1 : x % 2 ^ (1 + cumNu2 r 44) = r % 2 ^ (1 + cumNu2 r 44) :=
    mod_two_pow_le (by omega) h_cong
  exact (theorem_115a_cumNu2_congr_two_pow x r 44 hr h1).1
theorem dyadicShell_divisible_by_2_pow_71 (B_s : ℕ) (hB : 72 ≤ B_s) :
    2 ^ B_s - 2 ^ (B_s - 1) = 2 ^ 71 * 2 ^ (B_s - 72) := by
  have hpow : 2 ^ B_s = 2 ^ (B_s - 1) * 2 := by
    have : B_s = (B_s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  have hlen : 2 ^ B_s - 2 ^ (B_s - 1) = 2 ^ (B_s - 1) := by omega
  rw [hlen, ← pow_add]
  congr 1
  omega
theorem two_adic_zero_wave_global_reduction
    (w : ℕ → ℕ → ℚ)
    (h_w_nonneg : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, 0 ≤ w B_s x)
    (h_w_surv : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, oddGhostSurvives x → (1 : ℚ) ≤ w B_s x)
    (h_two_adic_density : ∀ B_s : ℕ, 2 ≤ B_s →
      |(∑ x ∈ dyadicShell B_s, w B_s x) - (286 : ℚ) / 10 ^ 13| ≤ (240 : ℚ) / 2401 + 1 / 2000) :
    GlobalConvergenceStatement := by
  refine beale_collatz_zero_base_floor_closure w (fun _ => 0) (fun _ => 0)
    h_w_nonneg h_w_surv
    (fun B_s hB => by
      have h1 := h_two_adic_density B_s hB
      simp only [add_zero, abs_zero] at h1 ⊢
      exact h1)
    (fun _ _ => by simp only [abs_zero]; norm_num)
    (fun _ _ => by simp only [abs_zero]; norm_num)
end BealeCollatz.TwoAdicShellPeriodicity
