import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import BealeCollatz.MultiBlockLinearDrop
import BealeCollatz.BealeMod6nCycleGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealeCollatz.TrajectoryClosureLaws

open BealeCollatz.TrustedCore BealeCollatz.ShellDefs

/-- Exact valuation `nu2 (2 * y) = 1` for every odd integer `y`. -/
lemma nu2_two_mul_odd (y : ℕ) (hy : Odd y) : nu2 (2 * y) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hy_ne : y ≠ 0 := (Odd.pos hy).ne'
  have hnot2 : ¬ 2 ∣ y := by
    rcases hy with ⟨m, rfl⟩
    intro ⟨c, hc⟩
    have hmod : (2 * m + 1) % 2 = (2 * c) % 2 := congrArg (· % 2) hc
    simp at hmod
  unfold nu2
  rw [if_neg (by positivity), padicValNat.mul (by norm_num) hy_ne,
      padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd hnot2, add_zero]

/-- Single accelerated Syracuse step along a `3 (mod 4)` climbing spine `2^k * m - 1` (`k ≥ 2`). -/
lemma syracuseOdd_two_pow_mul_sub_one (k m : ℕ) (hk : 2 ≤ k) (hm : Odd m) :
    syracuseOdd (2 ^ k * m - 1) = 3 * 2 ^ (k - 1) * m - 1 := by
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
  have hk2 : k - 1 = (k - 2) + 1 := by
    have h1 : 1 ≤ k - 1 := Nat.le_sub_of_add_le (by linarith)
    exact (Nat.sub_add_cancel h1).symm
  have hm1 : 1 ≤ m := (Odd.pos hm).nat_succ_le
  have hp1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have hge1 : 1 ≤ 2 ^ k * m := by
    rw [hk1, pow_succ']
    nlinarith
  have hge2 : 1 ≤ 3 * 2 ^ (k - 1) * m := by nlinarith
  have h3x1 : 3 * (2 ^ k * m - 1) + 1 = 2 * (3 * 2 ^ (k - 1) * m - 1) := by
    have hpow_eq : 2 ^ k * m = 2 * (2 ^ (k - 1) * m) := by
      conv_lhs => rw [hk1, pow_succ']
      ring
    zify [hge1, hge2] at hpow_eq ⊢
    linarith
  have hodd_next : Odd (3 * 2 ^ (k - 1) * m - 1) := by
    have hsplit : 3 * 2 ^ (k - 1) * m = 2 * (3 * 2 ^ (k - 2) * m) := by
      rw [hk2, pow_succ']; ring
    have hge3 : 1 ≤ 3 * 2 ^ (k - 2) * m := by nlinarith
    refine ⟨3 * 2 ^ (k - 2) * m - 1, ?_⟩
    zify [hge2, hge3] at hsplit ⊢
    linarith
  have hnu : nu2 (3 * (2 ^ k * m - 1) + 1) = 1 := by
    rw [h3x1]
    exact nu2_two_mul_odd _ hodd_next
  unfold syracuseOdd
  rw [hnu, h3x1, pow_one]
  exact Nat.mul_div_cancel_left _ (by norm_num)

/-- **Unconditional Climbing-Streak Exact Trajectory**:
Starting from `2^k * m - 1` (`Odd m`), the first `k - 1` accelerated Syracuse iterates
follow `3^j * 2^(k - j) * m - 1` deterministically. -/
theorem climbing_streak_exact_orbit (k m j : ℕ) (hm : Odd m) (hj : j + 1 ≤ k) :
    syracuseIter j (2 ^ k * m - 1) = 3 ^ j * 2 ^ (k - j) * m - 1 := by
  induction j with
  | zero => simp [syracuseIter]
  | succ j ih =>
    rw [BealeMod6nCycleGate.syracuseIter_succ_outer, ih (by linarith)]
    have hk_sub : 2 ≤ k - j := Nat.le_sub_of_add_le (by linarith)
    have hodd_j : Odd (3 ^ j * m) := Odd.mul (Odd.pow (by decide)) hm
    have hstep := syracuseOdd_two_pow_mul_sub_one (k - j) (3 ^ j * m) hk_sub hodd_j
    have hsub1 : (k - j) - 1 = k - (j + 1) := Nat.sub_sub k j 1
    have hmul_assoc : 3 ^ j * 2 ^ (k - j) * m = 2 ^ (k - j) * (3 ^ j * m) := by ring
    rw [hmul_assoc, hstep, hsub1, pow_succ']
    ring_nf

/-- **Unconditional Climbing-Streak Termination in a `1 (mod 4)` Drop**:
No trajectory can climb forever: after `k - 1` steps, `2^k * m - 1` is forced onto `1 (mod 4)`. -/
theorem climbing_streak_lands_mod_four_eq_one (k m : ℕ) (hk : 1 ≤ k) (hm : Odd m) :
    syracuseIter (k - 1) (2 ^ k * m - 1) % 4 = 1 := by
  have horb := climbing_streak_exact_orbit k m (k - 1) hm (by
    have hsub_add : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    linarith)
  have hsub : k - (k - 1) = 1 := Nat.sub_sub_self hk
  rw [horb, hsub, pow_one]
  have hodd_prod : Odd (3 ^ (k - 1) * m) := Odd.mul (Odd.pow (by decide)) hm
  rcases hodd_prod with ⟨q, hq⟩
  have hge : 1 ≤ 3 ^ (k - 1) * 2 * m := by
    have : 1 ≤ 3 ^ (k - 1) * m := (Odd.pos ⟨q, hq⟩).nat_succ_le
    linarith
  have heq4 : 3 ^ (k - 1) * 2 * m - 1 = 4 * q + 1 := by
    zify [hge]
    linarith
  rw [heq4]
  simp

/-- **Unconditional 1-Cycle Exclusion**:
No odd integer `x ≥ 3` can be a fixed point of the accelerated Syracuse map (`syracuseIter 1 x ≠ x`). -/
theorem no_syracuse_one_cycle (x : ℕ) (hx : Odd x) (hx3 : 3 ≤ x) :
    syracuseIter 1 x ≠ x := by
  intro hcyc
  have hspec := (syracuseOdd_spec x hx).2
  have hodd1 : syracuseOdd x = x := hcyc
  rw [hodd1] at hspec
  have hnu : 2 ≤ nu2 (3 * x + 1) := by
    by_contra hlt
    have hle1 : nu2 (3 * x + 1) ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    rcases Nat.eq_zero_or_pos (nu2 (3 * x + 1)) with h0 | hpos
    · rw [h0, pow_zero, one_mul] at hspec; linarith
    · have h1 : nu2 (3 * x + 1) = 1 := by linarith
      rw [h1, pow_one] at hspec; linarith
  have hpow4 : 4 ≤ 2 ^ nu2 (3 * x + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ nu2 (3 * x + 1) := MultiBlockLinearDrop.two_pow_le_two_pow hnu
  nlinarith

/-- **Unconditional 2-Cycle Exclusion**:
No odd integer `x ≥ 3` can return to `x` in 2 accelerated Syracuse steps (`syracuseIter 2 x ≠ x`). -/
theorem no_syracuse_two_cycle (x : ℕ) (hx : Odd x) (hx3 : 3 ≤ x) :
    syracuseIter 2 x ≠ x := by
  intro hcyc
  set y := syracuseOdd x
  have hy_odd : Odd y := (syracuseOdd_spec x hx).1
  have hy_step : syracuseOdd y = x := hcyc
  have hy3 : 3 ≤ y := by
    rcases hy_odd with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · subst hq0
      have hy1 : y = 1 := by linarith
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h4eq : 3 * 1 + 1 = 2 ^ 2 := by norm_num
      have hnu4 : nu2 (3 * 1 + 1) = 2 := by
        unfold nu2
        rw [h4eq, if_neg (by norm_num), padicValNat.prime_pow 2]
      have hsyr1 : syracuseOdd 1 = 1 := by
        unfold syracuseOdd
        rw [hnu4, h4eq]
        norm_num
      rw [hy1, hsyr1] at hy_step
      linarith
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      linarith
  set v1 := nu2 (3 * x + 1)
  set v2 := nu2 (3 * y + 1)
  have heq1 : 2 ^ v1 * y = 3 * x + 1 := (syracuseOdd_spec x hx).2
  have heq2 : 2 ^ v2 * x = 3 * y + 1 := by
    have h := (syracuseOdd_spec y hy_odd).2
    rwa [hy_step] at h
  have hcomb : 2 ^ (v1 + v2) * x = 9 * x + 3 + 2 ^ v1 := by
    calc 2 ^ (v1 + v2) * x
        = 2 ^ v1 * (2 ^ v2 * x) := by rw [pow_add]; ring
      _ = 2 ^ v1 * (3 * y + 1) := by rw [heq2]
      _ = 3 * (2 ^ v1 * y) + 2 ^ v1 := by ring
      _ = 3 * (3 * x + 1) + 2 ^ v1 := by rw [heq1]
      _ = 9 * x + 3 + 2 ^ v1 := by ring
  have hv1_pos : 1 ≤ 2 ^ v1 := Nat.one_le_two_pow
  have hv_gt8 : 2 ^ 3 * x < 2 ^ (v1 + v2) * x := by linarith
  have hv_lt : 2 ^ 3 < 2 ^ (v1 + v2) := Nat.lt_of_mul_lt_mul_right hv_gt8
  have hv_ge4 : 4 ≤ v1 + v2 := by
    by_contra hlt
    have hle3 : v1 + v2 ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hpow_le : 2 ^ (v1 + v2) ≤ 2 ^ 3 := MultiBlockLinearDrop.two_pow_le_two_pow hle3
    linarith
  have hpow16 : 16 ≤ 2 ^ (v1 + v2) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (v1 + v2) := MultiBlockLinearDrop.two_pow_le_two_pow hv_ge4
  have hv1_le_x : 2 ^ v1 ≤ x := by nlinarith
  nlinarith

end BealeCollatz.TrajectoryClosureLaws