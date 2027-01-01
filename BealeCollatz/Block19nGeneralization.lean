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

theorem syracuseAffineConst_le_two_pow (x S : ℕ) (hx : Odd x) :
    syracuseAffineConst S x ≤ 2 ^ cumNu2 x S := by
  induction S with
  | zero =>
    simp [syracuseAffineConst, cumNu2]
  | succ S ih =>
    have hodd_S : Odd (syracuseIter S x) := odd_syracuseIter S x hx
    have hnu1 : 1 ≤ nu2 (3 * syracuseIter S x + 1) := (syracuseOdd_spec (syracuseIter S x) hodd_S).1
    have hnu2 : 2 ≤ nu2 (3 * syracuseIter S x + 1) ∨ nu2 (3 * syracuseIter S x + 1) = 1 := by
      rcases eq_or_lt_of_le hnu1 with h1 | hgt
      · exact Or.inr h1.symm
      · exact Or.inl hgt
    have hcum : cumNu2 x (S + 1) = cumNu2 x S + nu2 (3 * syracuseIter S x + 1) := by
      simp [cumNu2]
    simp only [syracuseAffineConst]
    rw [hcum, pow_add]
    have hpow_ge2 : 2 ≤ 2 ^ nu2 (3 * syracuseIter S x + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ nu2 (3 * syracuseIter S x + 1) := two_pow_le_two_pow hnu1
    have hpow_ge4_or : 4 ≤ 2 ^ nu2 (3 * syracuseIter S x + 1) ∨ nu2 (3 * syracuseIter S x + 1) = 1 := by
      rcases hnu2 with h2 | h1
      · left
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ nu2 (3 * syracuseIter S x + 1) := two_pow_le_two_pow h2
      · exact Or.inr h1
    rcases hpow_ge4_or with h4 | h1
    · nlinarith [show 0 < 2 ^ cumNu2 x S from by positivity]
    · have h31 : 3 * syracuseIter S x + 1 = 2 * syracuseIter (S + 1) x := by
        have hstep := (syracuseOdd_spec (syracuseIter S x) hodd_S).2
        rw [h1, pow_one, syracuseIter_succ_comm] at hstep
        exact hstep
      have hodd_next : Odd (syracuseIter (S + 1) x) := odd_syracuseIter (S + 1) x hx
      exfalso
      rcases hodd_S with ⟨k, hk⟩
      rcases hodd_next with ⟨m, hm⟩
      linarith

end Symbolic19nInduction

theorem not_ghostSurvives_of_19n_valuation_quota {x n : ℕ}
    (hx : Odd x) (h_large : 3 ^ (19 * n) ≤ x) (hn : 1 ≤ n)
    (hnu : 31 * n + 1 ≤ cumNu2 x (19 * n)) :
    ¬ ghostSurvives x := by
  intro hsurv
  have hx2 : 2 ≤ x := by
    have h3 : 3 ≤ 3 ^ (19 * n) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (19 * n) := Nat.pow_le_pow_right (by norm_num) (by linarith)
    linarith
  have h_thresh : 2 * 3 ^ (19 * n) < 2 ^ cumNu2 x (19 * n) :=
    lt_of_lt_of_le (two_mul_three_pow_19n_lt_two_pow n hn) (two_pow_le_two_pow hnu)
  have h_ineq : 2 ^ cumNu2 x (19 * n) * syracuseIter (19 * n) x ≤
      3 ^ (19 * n) * x + 2 ^ cumNu2 x (19 * n) := by
    rw [syracuseIter_19n_symbolic_affine x n hx]
    exact Nat.add_le_add_left (syracuseAffineConst_le_two_pow x (19 * n) hx) _
  exact hsurv ⟨19 * n, MultiBlockLinearDrop.syracuseIter_lt_of_two_mul_three_pow_lt
    x (19 * n) (cumNu2 x (19 * n)) hx2 hx h_large h_thresh h_ineq⟩

theorem shell_half_contraction_lt_one (B_s : ℕ) (hB : 5 ≤ B_s)
    (ρ : ℚ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2) :
    ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s < 1 := by
  have hpow_le : ρ ^ B_s ≤ (1 / 2 : ℚ) ^ B_s := pow_le_pow_left₀ hρ0 hρ_half B_s
  have h_mul : ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s ≤ ((2 : ℚ) ^ (B_s - 5)) * (1 / 2 : ℚ) ^ B_s :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have h_eq : ((2 : ℚ) ^ (B_s - 5)) * (1 / 2 : ℚ) ^ B_s = 1 / 32 := by
    have h_split : B_s = (B_s - 5) + 5 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB
      ring
    conv_lhs => rw [h_split]
    rw [pow_add, one_div, inv_pow]
    have h_ne : ((2 : ℚ) ^ (B_s - 5)) ≠ 0 := by positivity
    field_simp [h_ne]
    norm_num
  linarith

end BealeCollatz.Block19nGeneralization