import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealeCollatz.MultiBlockLinearDrop

open Classical
open BealeCollatz.TrustedCore BealeCollatz.ShellDefs

abbrev ghostSurvives (x : ℕ) : Prop := oddGhostSurvives x

/-- Simple induction proving 2 ^ a ≤ 2 ^ b whenever  ≤ b. -/
lemma two_pow_le_two_pow {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pow_succ, Nat.mul_two]
    omega

/-- Simple induction proving  ^ n < b ^ n whenever  < b and 1 ≤ n. -/
lemma pow_lt_pow_of_ge_one {a b n : ℕ} (hab : a < b) (hn : 1 ≤ n) : a ^ n < b ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hab
  | succ k hk ih =>
    have hb_pos : 0 < b := by omega
    rw [pow_succ, pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_le ih (Nat.le_of_lt hab) hb_pos

/-- **General Multi-Block Linear Drop (
 = 1 to ∞)**:
If an odd integer 
 ≥ 3 reaches an accelerated Syracuse iterate syracuseIter S n
satisfying 2 ^ Q * syracuseIter S n ≤ 3 ^ S * n + 2 ^ Q with 3 ^ S ≤ n and
2 * 3 ^ S < 2 ^ Q, then syracuseIter S n < n, eliminating 
 from ghostSurvives. -/
theorem not_ghostSurvives_of_linear_drop_bound
    (n S Q : ℕ) (hn : Odd n)
    (_h_large : 3 ^ S ≤ n)
    (h_thresh : 2 * 3 ^ S < 2 ^ Q)
    (h_ineq : 2 ^ Q * syracuseIter S n ≤ 3 ^ S * n + 2 ^ Q) :
    ¬ ghostSurvives n := by
  intro ⟨_, _, hsurv⟩
  have hge : n ≤ syracuseIter S n := hsurv S
  have hmul : 2 ^ Q * n ≤ 2 ^ Q * syracuseIter S n := Nat.mul_le_mul_left (2 ^ Q) hge
  have hcomb : 2 ^ Q * n ≤ 3 ^ S * n + 2 ^ Q := le_trans hmul h_ineq
  have hn2 : 2 ≤ n := by
    have hodd_pos : n % 2 = 1 := Nat.odd_iff.mp hn
    omega
  have hsub_le : 3 ^ S ≤ 2 ^ Q := by omega
  have hdiff : 2 ^ Q < (2 ^ Q - 3 ^ S) + (2 ^ Q - 3 ^ S) := by omega
  have hmul_diff : (2 ^ Q - 3 ^ S) + (2 ^ Q - 3 ^ S) ≤ n * (2 ^ Q - 3 ^ S) := by
    calc (2 ^ Q - 3 ^ S) + (2 ^ Q - 3 ^ S)
      _ = 2 * (2 ^ Q - 3 ^ S) := (Nat.two_mul _).symm
      _ ≤ n * (2 ^ Q - 3 ^ S) := Nat.mul_le_mul_right (2 ^ Q - 3 ^ S) hn2
  have hdist : n * (2 ^ Q - 3 ^ S) + 3 ^ S * n = 2 ^ Q * n := by
    calc n * (2 ^ Q - 3 ^ S) + 3 ^ S * n
      _ = (2 ^ Q - 3 ^ S) * n + 3 ^ S * n := by rw [Nat.mul_comm n]
      _ = ((2 ^ Q - 3 ^ S) + 3 ^ S) * n := by rw [← Nat.add_mul]
      _ = 2 ^ Q * n := by rw [Nat.sub_add_cancel hsub_le]
  linarith

/-- **Symbolic 19n (
 = 1 to ∞) Linear Drop Theorem**:
For every block count 
 ≥ 1 (
 = 1 to ∞) and every odd x ≥ 3 ^ (19 * n),
if the 19n-step accelerated affine equation 2 ^ V * syracuseIter (19 * n) x = 3 ^ (19 * n) * x + C
holds with C ≤ 2 ^ V and V ≥ 31 * n + 1, then syracuseIter (19 * n) x < x (¬ ghostSurvives x). -/
theorem not_ghostSurvives_of_19n_linear_drop
    (n x V C : ℕ) (hn : 1 ≤ n) (hx_odd : Odd x)
    (hx_large : 3 ^ (19 * n) ≤ x)
    (h_aff : 2 ^ V * syracuseIter (19 * n) x = 3 ^ (19 * n) * x + C)
    (hC : C ≤ 2 ^ V)
    (hV : 31 * n + 1 ≤ V) :
    ¬ ghostSurvives x := by
  have h_pow19 : 2 * 3 ^ 19 < 2 ^ 31 := by norm_num
  have h4 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := two_pow_le_two_pow hn
  have h_pow_n : 2 * 3 ^ (19 * n) < 2 ^ V := by
    calc 2 * 3 ^ (19 * n)
      _ ≤ 2 ^ n * 3 ^ (19 * n) := Nat.mul_le_mul_right (3 ^ (19 * n)) h4
      _ = (2 * 3 ^ 19) ^ n := by rw [mul_pow, ← pow_mul]
      _ < (2 ^ 31) ^ n := pow_lt_pow_of_ge_one h_pow19 hn
      _ = 2 ^ (31 * n) := by rw [← pow_mul]
      _ < 2 ^ (31 * n + 1) := by
          rw [pow_succ, Nat.mul_two]
          have hpos : 0 < 2 ^ (31 * n) := pow_pos (by norm_num) (31 * n)
          omega
      _ ≤ 2 ^ V := two_pow_le_two_pow hV
  have h_ineq : 2 ^ V * syracuseIter (19 * n) x ≤ 3 ^ (19 * n) * x + 2 ^ V := by
    rw [h_aff]
    exact Nat.add_le_add_left hC (3 ^ (19 * n) * x)
  exact not_ghostSurvives_of_linear_drop_bound x (19 * n) V hx_odd hx_large h_pow_n h_ineq

end BealeCollatz.MultiBlockLinearDrop
