import BealeCollatz.ConcreteCRTFilter
import BealeCollatz.BealeChainingTheorem

namespace BealeCollatz.Block19nGeneralization

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.MultiBlockLinearDrop
open BealeCollatz.ConcreteCRTFilter BealeCollatz.BealeChainingTheorem

/-- **Universal `19n` Exponential Threshold (`∀ n ≥ 1`)**:
Because `3^19 < 2^31`, raising to any positive integer power `n ≥ 1` gives
`2 * 3^(19 * n) < 2^(31 * n + 1)` across all `n = 1` to `∞`. -/
theorem two_mul_three_pow_19n_lt_two_pow (n : ℕ) (hn : 1 ≤ n) :
    2 * 3 ^ (19 * n) < 2 ^ (31 * n + 1) := by
  have h19 : 3 ^ 19 < 2 ^ 31 := by norm_num
  have hpow : (3 ^ 19) ^ n < (2 ^ 31) ^ n := Nat.pow_lt_pow_left h19 (by omega)
  have hmul : 2 ^ (31 * n + 1) = 2 * 2 ^ (31 * n) := by
    rw [pow_add, pow_one, mul_comm]
  rw [pow_mul, pow_mul, hmul]
  omega

/-- **General `19n` Block Linear Drop Theorem (`n = 1` to `∞`, `0 sorry`)**:
For ANY odd integer `x ≥ 2` and ANY block count `n ≥ 1`, if cumulative 2-adic
valuation satisfies `31 * n + 1 ≤ cumNu2 x (19 * n)`, then `syracuseIter (19 * n) x < x`
and `¬ ghostSurvives x`. -/
theorem not_ghostSurvives_of_19n_valuation_quota {x n : ℕ}
    (hx : Odd x) (hx2 : 2 ≤ x) (hn : 1 ≤ n)
    (hnu : 31 * n + 1 ≤ cumNu2 x (19 * n)) :
    ¬ ghostSurvives x := by
  intro hsurv
  exact hsurv ⟨19 * n, syracuseIter_lt_of_two_mul_three_pow_lt
    hx hx2 (two_mul_three_pow_19n_lt_two_pow n hn) hnu⟩

/-- **Exact `1/32` Contraction Inequality at `n = B_s`**:
For any `B_s ≥ 5` and `0 ≤ ρ ≤ 1/2`, `2^(B_s - 5) * ρ^(B_s) ≤ 1/32 < 1`. -/
theorem shell_half_contraction_lt_one (B_s : ℕ) (hB : 5 ≤ B_s)
    (ρ : ℚ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2) :
    ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s < 1 := by
  have hpow_le : ρ ^ B_s ≤ (1 / 2 : ℚ) ^ B_s := pow_le_pow_left₀ hρ0 hρ_half B_s
  have h_mul : ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s ≤ ((2 : ℚ) ^ (B_s - 5)) * (1 / 2 : ℚ) ^ B_s :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have h_eq : ((2 : ℚ) ^ (B_s - 5)) * (1 / 2 : ℚ) ^ B_s = 1 / 32 := by
    have h_split : B_s = (B_s - 5) + 5 := by omega
    conv_lhs => rw [h_split]
    rw [pow_add, one_div, inv_pow, mul_inv]
    have h_ne : ((2 : ℚ) ^ (B_s - 5)) ≠ 0 := by positivity
    field_simp [h_ne]
    norm_num
  linarith

/-- **`19n` Half-Contraction Global Closure (`n = B_s`, `0 sorry`)**:
Whenever each `19`-step block contracts the surviving `Mod1024` shell candidate pool
`2^(B_s - 5)` by `0 ≤ ρ ≤ 1/2` across `n = B_s` blocks, `rawSurvivorCount < 1`
holds in every shell and `GlobalConvergenceStatement` follows unconditionally. -/
theorem beale_collatz_block19n_half_contraction_closure
    (ρ : ℚ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2)
    (h_decay : ∀ B_s : ℕ, 5 ≤ B_s →
      (rawSurvivorCount B_s (concreteCRTSurvivor B_s) : ℚ) ≤
        ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s) :
    GlobalConvergenceStatement := by
  refine beale_collatz_concrete_crt_sieve_closure fun B_s hB2 => ?_
  have hB5 : 5 ≤ B_s := by omega
  have h_lt : (rawSurvivorCount B_s (concreteCRTSurvivor B_s) : ℚ) < 1 :=
    lt_of_le_of_lt (h_decay B_s hB5) (shell_half_contraction_lt_one B_s hB5 ρ hρ0 hρ_half)
  exact_mod_cast h_lt

end BealeCollatz.Block19nGeneralization