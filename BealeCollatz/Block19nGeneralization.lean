import BealeCollatz.ShellDefs
import BealeCollatz.ConcreteCRTFilter
import BealeCollatz.BealeChainingTheorem

namespace BealeCollatz.Block19nGeneralization
open Classical
open BealeCollatz.ShellDefs

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellDefs
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.MultiBlockLinearDrop
open BealeCollatz.ConcreteCRTFilter BealeCollatz.BealeChainingTheorem

theorem two_mul_three_pow_19n_lt_two_pow (n : ℕ) (hn : 1 ≤ n) :
    2 * 3 ^ (19 * n) < 2 ^ (31 * n + 1) := by
  have h19 : 3 ^ 19 < 2 ^ 31 := by norm_num
  have hpow : (3 ^ 19) ^ n < (2 ^ 31) ^ n := Nat.pow_lt_pow_left h19 (by norm_num at hn ⊢; linarith)
  have hmul : 2 ^ (31 * n + 1) = 2 * 2 ^ (31 * n) := by
    rw [pow_add, pow_one, mul_comm]
  rw [hmul, pow_mul, pow_mul]
  exact Nat.mul_lt_mul_of_pos_left hpow (by norm_num)

section Symbolic19nInduction

/-- Symbolic affine invariant along `S` Syracuse steps: `2^{V_S(x)} * T^{(S)}(x) = 3^S * x + C_S(x)`. -/
def syracuseAffineConst : ℕ → ℕ → ℕ
  | 0, _ => 0
  | S + 1, x => 3 * syracuseAffineConst S x + 2 ^ cumNu2 x S

theorem syracuseIter_symbolic_affine (x S : ℕ) (hx : Odd x) :
    2 ^ cumNu2 x S * syracuseIter S x = 3 ^ S * x + syracuseAffineConst S x := by
  induction S with
  | zero =>
    simp [cumNu2, syracuseIter, syracuseAffineConst]
  | succ S ih =>
    have hodd_S : Odd (syracuseIter S x) := odd_syracuseIter S x hx
    have hstep := (syracuseOdd_spec (syracuseIter S x) hodd_S).2
    have hcum : cumNu2 x (S + 1) = cumNu2 x S + nu2 (3 * syracuseIter S x + 1) := by
      simp [cumNu2]
    rw [hcum, pow_add, mul_assoc, syracuseIter_succ_comm S x, hstep]
    simp only [syracuseAffineConst, pow_succ']
    calc
      2 ^ cumNu2 x S * (3 * syracuseIter S x + 1)
        = 3 * (2 ^ cumNu2 x S * syracuseIter S x) + 2 ^ cumNu2 x S := by ring
      _ = 3 * (3 ^ S * x + syracuseAffineConst S x) + 2 ^ cumNu2 x S := by rw [ih]
      _ = 3 * 3 ^ S * x + (3 * syracuseAffineConst S x + 2 ^ cumNu2 x S) := by ring

/-- Inductive `19n` block representation (`n = 1 -> ∞`) without finite lookup tables. -/
theorem syracuseIter_19n_symbolic_affine (x n : ℕ) (hx : Odd x) :
    2 ^ cumNu2 x (19 * n) * syracuseIter (19 * n) x =
      3 ^ (19 * n) * x + syracuseAffineConst (19 * n) x :=
  syracuseIter_symbolic_affine x (19 * n) hx

end Symbolic19nInduction

theorem not_ghostSurvives_of_19n_valuation_quota {x n : ℕ}
    (hx : Odd x) (h_large : 2 * 3 ^ (19 * n) ≤ x) (hn : 1 ≤ n)
    (hnu : 31 * n + 1 ≤ cumNu2 x (19 * n)) :
    ¬ ghostSurvives x := by
  intro hsurv
  set S := 19 * n
  set V := cumNu2 x S
  have h_thresh : 2 * 3 ^ S < 2 ^ V :=
    lt_of_lt_of_le (two_mul_three_pow_19n_lt_two_pow n hn) (two_pow_le_two_pow hnu)
  have h_aff : 2 ^ V * syracuseIter S x ≤ 3 ^ S * x + (3 ^ S - 1) * 2 ^ V := by
    rw [mul_comm (2 ^ V) (syracuseIter S x)]
    exact syracuseIter_affine_le x S hx
  have h_3S_pos : 1 ≤ 3 ^ S := Nat.one_le_pow S 3 (by norm_num)
  have h_2V_pos : 0 < 2 ^ V := by positivity
  have h_c_lt : (3 ^ S - 1) * 2 ^ V < 3 ^ S * 2 ^ V := by
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt h_3S_pos (by norm_num)) h_2V_pos
  have h_quad : 3 ^ S * 2 ^ V ≤ (2 ^ V - 3 ^ S) * x := by
    have h_le_V : 2 * 3 ^ S ≤ 2 ^ V := le_of_lt h_thresh
    calc
      3 ^ S * 2 ^ V
          ≤ 3 ^ S * 2 ^ V + 3 ^ S * (2 ^ V - 2 * 3 ^ S) := Nat.le_add_right _ _
      _ = (2 ^ V - 3 ^ S) * (2 * 3 ^ S) := by
          zify [show 3 ^ S ≤ 2 ^ V by linarith, h_le_V]
          ring
      _ ≤ (2 ^ V - 3 ^ S) * x := Nat.mul_le_mul_left _ h_large
  have h_strict : 2 ^ V * syracuseIter S x < 2 ^ V * x := by
    calc
      2 ^ V * syracuseIter S x
          ≤ 3 ^ S * x + (3 ^ S - 1) * 2 ^ V := h_aff
      _ < 3 ^ S * x + 3 ^ S * 2 ^ V := Nat.add_lt_add_left h_c_lt _
      _ ≤ 3 ^ S * x + (2 ^ V - 3 ^ S) * x := Nat.add_le_add_left h_quad _
      _ = 2 ^ V * x := by
          zify [show 3 ^ S ≤ 2 ^ V by linarith]
          ring
  have hlt : syracuseIter S x < x := Nat.lt_of_mul_lt_mul_left h_strict
  exact hsurv ⟨S, hlt⟩

theorem shell_half_contraction_lt_one (B_s : ℕ) (hB : 5 ≤ B_s)
    (ρ : ℚ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2) :
    ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s < 1 := by
  have hpow_le : ρ ^ B_s ≤ (1 / 2 : ℚ) ^ B_s := pow_le_pow_left₀ hρ0 hρ_half B_s
  have h_mul : ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s ≤ ((2 : ℚ) ^ (B_s - 5)) * (1 / 2 : ℚ) ^ B_s :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have h_eq : ((2 : ℚ) ^ (B_s - 5)) * (1 / 2 : ℚ) ^ B_s = 1 / 32 := by
    have h_split : B_s = (B_s - 5) + 5 := (Nat.sub_add_cancel hB).symm
    conv_lhs => rw [h_split]
    rw [pow_add, one_div, inv_pow]
    have h_ne : ((2 : ℚ) ^ (B_s - 5)) ≠ 0 := by positivity
    field_simp [h_ne]
    norm_num
  linarith

end BealeCollatz.Block19nGeneralization