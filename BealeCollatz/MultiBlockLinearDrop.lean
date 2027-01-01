import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealeCollatz.MultiBlockLinearDrop

open Classical
open BealeCollatz.TrustedCore BealeCollatz.ShellDefs

/-- Simple induction proving 2 ^ a ≤ 2 ^ b whenever a ≤ b. -/
lemma two_pow_le_two_pow {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, pow_succ, Nat.mul_two]
    exact le_trans (ih (Nat.le_add_right a d)) (Nat.le_add_right _ _)

/-- Direct induction proving 2 * 3 ^ (19 * n) < 2 ^ (31 * n + 1) for all 1 ≤ n. -/
lemma nineteen_block_threshold (n : ℕ) (hn : 1 ≤ n) :
    2 * 3 ^ (19 * n) < 2 ^ (31 * n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 3 ^ 19 < 2 ^ 31 := by norm_num
    have hexp3 : 19 * (k + 1) = 19 * k + 19 := by ring
    have hexp2 : 31 * (k + 1) + 1 = (31 * k + 1) + 31 := by ring
    rw [hexp3, hexp2, pow_add, pow_add]
    nlinarith [show 0 < 3 ^ (19 * k) from by positivity, show 0 < 2 ^ (31 * k + 1) from by positivity]

/-- Direct drop lemma proving syracuseIter S n < n whenever 2 ^ Q * syracuseIter S n ≤ 3 ^ S * n + 2 ^ Q
with 2 ≤ n, Odd n, and 2 * 3 ^ S < 2 ^ Q. -/
theorem syracuseIter_lt_of_two_mul_three_pow_lt
    (n S Q : ℕ) (hn2 : 2 ≤ n) (_hn : Odd n)
    (_h_large : 3 ^ S ≤ n)
    (h_thresh : 2 * 3 ^ S < 2 ^ Q)
    (h_ineq : 2 ^ Q * syracuseIter S n ≤ 3 ^ S * n + 2 ^ Q) :
    syracuseIter S n < n := by
  by_contra hge
  push_neg at hge
  have hmul : 2 ^ Q * n ≤ 2 ^ Q * syracuseIter S n := Nat.mul_le_mul_left (2 ^ Q) hge
  have hcomb : 2 ^ Q * n ≤ 3 ^ S * n + 2 ^ Q := le_trans hmul h_ineq
  rw [Nat.two_mul] at h_thresh
  have hsub_le : 3 ^ S ≤ 2 ^ Q := by linarith [Nat.zero_le (3 ^ S)]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsub_le
  rw [hd] at h_thresh
  have hd_gt : 3 ^ S < d := by linarith
  have hmul_d : d + d ≤ n * d := by
    calc d + d
      _ = 2 * d := (Nat.two_mul d).symm
      _ ≤ n * d := Nat.mul_le_mul_right d hn2
  have hstrict : 3 ^ S * n + 2 ^ Q < 2 ^ Q * n := by
    calc 3 ^ S * n + 2 ^ Q
      _ = 3 ^ S * n + (3 ^ S + d) := by rw [hd]
      _ < 3 ^ S * n + (d + d) := by linarith
      _ ≤ 3 ^ S * n + n * d := Nat.add_le_add_left hmul_d _
      _ = n * d + 3 ^ S * n := Nat.add_comm _ _
      _ = d * n + 3 ^ S * n := by rw [Nat.mul_comm n d]
      _ = (3 ^ S + d) * n := by ring
      _ = 2 ^ Q * n := by rw [← hd]
  exact not_lt_of_ge hcomb hstrict

/-- **General Multi-Block Linear Drop (S = 1 to ∞)**:
If an odd integer n ≥ 3 reaches an accelerated Syracuse iterate syracuseIter S n
satisfying 2 ^ Q * syracuseIter S n ≤ 3 ^ S * n + 2 ^ Q with 3 ^ S ≤ n and
2 * 3 ^ S < 2 ^ Q, then syracuseIter S n < n, eliminating n from oddGhostSurvives. -/
theorem not_ghostSurvives_of_linear_drop_bound
    (n S Q : ℕ) (hn : Odd n)
    (h_large : 3 ^ S ≤ n)
    (h_thresh : 2 * 3 ^ S < 2 ^ Q)
    (h_ineq : 2 ^ Q * syracuseIter S n ≤ 3 ^ S * n + 2 ^ Q) :
    ¬ oddGhostSurvives n := by
  intro ⟨hx3, _, hsurv⟩
  have hn2 : 2 ≤ n := by linarith
  have hlt := syracuseIter_lt_of_two_mul_three_pow_lt n S Q hn2 hn h_large h_thresh h_ineq
  have hge := hsurv S
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt hge)

/-- **Symbolic 19n (n = 1 to ∞) Linear Drop Theorem**:
For every block count n ≥ 1 and every odd x ≥ 3 ^ (19 * n),
if the 19n-step accelerated affine equation 2 ^ V * syracuseIter (19 * n) x = 3 ^ (19 * n) * x + C
holds with C ≤ 2 ^ V and V ≥ 31 * n + 1, then syracuseIter (19 * n) x < x (¬ oddGhostSurvives x). -/
theorem not_ghostSurvives_of_19n_linear_drop
    (n x V C : ℕ) (hn : 1 ≤ n) (hx_odd : Odd x)
    (hx_large : 3 ^ (19 * n) ≤ x)
    (h_aff : 2 ^ V * syracuseIter (19 * n) x = 3 ^ (19 * n) * x + C)
    (hC : C ≤ 2 ^ V)
    (hV : 31 * n + 1 ≤ V) :
    ¬ oddGhostSurvives x := by
  have h_pow_n : 2 * 3 ^ (19 * n) < 2 ^ V :=
    lt_of_lt_of_le (nineteen_block_threshold n hn) (two_pow_le_two_pow hV)
  have h_ineq : 2 ^ V * syracuseIter (19 * n) x ≤ 3 ^ (19 * n) * x + 2 ^ V := by
    rw [h_aff]
    exact Nat.add_le_add_left hC (3 ^ (19 * n) * x)
  exact not_ghostSurvives_of_linear_drop_bound x (19 * n) V hx_odd hx_large h_pow_n h_ineq

end BealeCollatz.MultiBlockLinearDrop