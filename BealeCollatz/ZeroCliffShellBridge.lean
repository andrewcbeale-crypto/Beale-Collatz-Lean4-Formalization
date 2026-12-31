import BealeCollatz.ZeroCliffModulusCollapse
import BealeCollatz.TwoAdicShellPeriodicity
import BealeCollatz.ConcreteShellWeight
namespace BealeCollatz.ZeroCliffShellBridge
open scoped BigOperators
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ZeroCliffModulusCollapse
open BealeCollatz.TwoAdicShellPeriodicity BealeCollatz.ConcreteShellWeight
theorem crt_shell_unique_representative (B_s : ℕ) (cp : ℕ → ℕ × ℕ)
    (h_valid : ∀ i : ℕ, 1 ≤ (cp i).1 ∧ 1 ≤ (cp i).2)
    {x y : ℕ} (hx : x ∈ dyadicShell B_s) (hy : y ∈ dyadicShell B_s)
    (h_cong : x % cumLockModulus cp (2 ^ B_s) = y % cumLockModulus cp (2 ^ B_s)) :
    x = y := by
  have h_gt := (theorem_110a_inductive_wiggle_room_pullback (2 ^ B_s) cp h_valid).2.1
  have hx_lt : x < cumLockModulus cp (2 ^ B_s) := lt_trans (Finset.mem_Ico.mp hx).2 h_gt
  have hy_lt : y < cumLockModulus cp (2 ^ B_s) := lt_trans (Finset.mem_Ico.mp hy).2 h_gt
  rw [← Nat.mod_eq_of_lt hx_lt, ← Nat.mod_eq_of_lt hy_lt, h_cong]
def crtShellWeight (survivingCRT : ℕ → ℕ → Prop) [DecidableRel survivingCRT] (B_s x : ℕ) : ℚ :=
  if survivingCRT B_s x then 1 else 0
theorem beale_collatz_zero_cliff_crt_shell_closure
    (survivingCRT : ℕ → ℕ → Prop) [DecidableRel survivingCRT]
    (h_impl : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, oddGhostSurvives x → survivingCRT B_s x)
    (h_card : ∀ B_s : ℕ, 2 ≤ B_s → rawSurvivorCount B_s (survivingCRT B_s) < 1) :
    GlobalConvergenceStatement := by
  refine two_adic_zero_wave_global_reduction (crtShellWeight survivingCRT)
    (fun B_s _ x _ => by unfold crtShellWeight; split_ifs <;> norm_num)
    (fun B_s hB x hx hsurv => by unfold crtShellWeight; rw [if_pos (h_impl B_s hB x hx hsurv)])
    (fun B_s hB => ?_)
  have h_zero : rawSurvivorCount B_s (survivingCRT B_s) = 0 := Nat.lt_one_iff.mp (h_card B_s hB)
  unfold rawSurvivorCount at h_zero
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h_zero
  have h_sum0 : ∑ x ∈ dyadicShell B_s, crtShellWeight survivingCRT B_s x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    unfold crtShellWeight
    rw [if_neg (h_zero hx)]
  rw [h_sum0]
  norm_num
end BealeCollatz.ZeroCliffShellBridge
