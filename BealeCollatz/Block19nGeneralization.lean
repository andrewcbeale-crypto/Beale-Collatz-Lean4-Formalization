import BealeCollatz.ConcreteCRTFilter
import BealeCollatz.BealeChainingTheorem

namespace BealeCollatz.Block19nGeneralization

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.MultiBlockLinearDrop
open BealeCollatz.ConcreteCRTFilter BealeCollatz.BealeChainingTheorem

theorem two_mul_three_pow_19n_lt_two_pow (n : ℕ) (hn : 1 ≤ n) :
    2 * 3 ^ (19 * n) < 2 ^ (31 * n + 1) := by
  have h19 : 3 ^ 19 < 2 ^ 31 := by norm_num
  have hpow : (3 ^ 19) ^ n < (2 ^ 31) ^ n := Nat.pow_lt_pow_left h19 (by omega)
  have hmul : 2 ^ (31 * n + 1) = 2 * 2 ^ (31 * n) := by
    rw [pow_add, pow_one, mul_comm]
  rw [hmul, pow_mul, pow_mul]
  exact Nat.mul_lt_mul_of_pos_left hpow (by norm_num)

theorem not_ghostSurvives_of_19n_valuation_quota {x n : ℕ}
    (hx : Odd x) (h_large : 3 ^ (19 * n) ≤ x) (hn : 1 ≤ n)
    (hnu : 31 * n + 1 ≤ cumNu2 x (19 * n)) :
    ¬ ghostSurvives x := by
  intro hsurv
  exact hsurv ⟨19 * n, syracuseIter_lt_of_two_mul_three_pow_lt
    hx h_large (two_mul_three_pow_19n_lt_two_pow n hn) hnu⟩

theorem shell_half_contraction_lt_one (B_s : ℕ) (hB : 5 ≤ B_s)
    (ρ : ℚ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2) :
    ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s < 1 := by
  have hpow_le : ρ ^ B_s ≤ (1 / 2 : ℚ) ^ B_s := pow_le_pow_left₀ hρ0 hρ_half B_s
  have h_mul : ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s ≤ ((2 : ℚ) ^ (B_s - 5)) * (1 / 2 : ℚ) ^ B_s :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have h_eq : ((2 : ℚ) ^ (B_s - 5)) * (1 / 2 : ℚ) ^ B_s = 1 / 32 := by
    have h_split : B_s = (B_s - 5) + 5 := by omega
    conv_lhs => rw [h_split]
    rw [pow_add, one_div, inv_pow, mul_inv_rev]
    have h_ne : ((2 : ℚ) ^ (B_s - 5)) ≠ 0 := by positivity
    field_simp [h_ne]
    norm_num
  linarith

end BealeCollatz.Block19nGeneralization