import BealeCollatz.Theorem115a
import BealeCollatz.ValuationPathInjection
import BealeCollatz.Definitions
import BealeCollatz.ConcreteSurvivorWiring
import BealeCollatz.ShellDefs

namespace BealeCollatz.MultiBlockLinearDrop

open BealeCollatz BealeCollatz.ConcreteSurvivorWiring BealeCollatz.Theorem115a BealeCollatz.ValuationPathInjection
open Classical
open BealeCollatz.ShellDefs

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring BealeCollatz.Step38LinearDrop

theorem syracuseIter_lt_of_two_mul_three_pow_lt {n S Q : ℕ}
    (hn : Odd n) (h_large : 3 ^ S ≤ n) (h_thresh : 2 * 3 ^ S < 2 ^ Q) (hnu : Q ≤ cumNu2 n S) :
    syracuseIter S n < n := by
  have h_bound := two_pow_cumNu2_mul_syracuseIter_le n S hn
  have h_powQ : 2 ^ Q ≤ 2 ^ cumNu2 n S := Nat.pow_le_pow_right (by norm_num) hnu
  have hQpos : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
  have hcum_ne : cumNu2 n S ≠ 0 := by
    intro h0
    simp [h0] at h_powQ
    have hpos3 : 1 ≤ 3 ^ S := Nat.one_le_pow S 3 (by norm_num)
    omega
  have h_pow_half : 2 ^ (cumNu2 n S - 1) * 2 = 2 ^ cumNu2 n S := by
    have h_eq : cumNu2 n S = (cumNu2 n S - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hcum_ne)).symm
    conv_rhs => rw [h_eq, pow_succ]
  have h_double : 2 ^ cumNu2 n S * (2 * syracuseIter S n) ≤
      2 * 3 ^ S * n + (3 ^ S - 1) * 2 ^ cumNu2 n S := by
    nlinarith
  have h_carry : (3 ^ S - 1) * 2 ^ cumNu2 n S < n * 2 ^ cumNu2 n S := by
    have h1 : 3 ^ S - 1 < n := Nat.sub_one_lt_of_le (Nat.one_le_pow S 3 (by norm_num)) h_large
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  have h_main : 2 * 3 ^ S * n < n * 2 ^ cumNu2 n S := by
    have h1 : 2 * 3 ^ S < 2 ^ cumNu2 n S := lt_of_lt_of_le h_thresh h_powQ
    have hpos3 : 1 ≤ 3 ^ S := Nat.one_le_pow S 3 (by norm_num)
    have hpos : 0 < n := Nat.lt_of_lt_of_le (Nat.one_le_pow S 3 (by norm_num)) h_large
    nlinarith
  have h_tot : 2 ^ cumNu2 n S * (2 * syracuseIter S n) < 2 ^ cumNu2 n S * (2 * n) := by
    linarith
  have h2 : 2 * syracuseIter S n < 2 * n := Nat.lt_of_mul_lt_mul_left h_tot
  omega

theorem not_ghostSurvives_of_mod_two_pow_linear_drop {n r S Q : ℕ}
    (hr : Odd r) (h_large : 3 ^ S ≤ n) (h_thresh : 2 * 3 ^ S < 2 ^ Q)
    (hnu : cumNu2 r S = Q) (h_cong : n % 2 ^ (Q + 1) = r % 2 ^ (Q + 1)) :
    ¬ ghostSurvives n := by
  have h_mod1 : n % 2 ^ (1 + cumNu2 r S) = r % 2 ^ (1 + cumNu2 r S) := by
    have hexp : 1 + cumNu2 r S = Q + 1 := by omega
    rw [hexp]; exact h_cong
  have h_nu_n : cumNu2 n S = Q := by
    rw [← hnu]; exact (theorem_115a_cumNu2_congr_two_pow n r S hr h_mod1).1
  have hn_odd : Odd n := by
    have h_mod2 : n % 2 = r % 2 := mod_two_pow_le (Nat.succ_pos Q) h_cong
    exact Nat.odd_iff.mpr (by rw [h_mod2]; exact Nat.odd_iff.mp hr)
  intro hsurv
  exact hsurv ⟨S, syracuseIter_lt_of_two_mul_three_pow_lt hn_odd h_large h_thresh h_nu_n.symm.le⟩

/-- **Universal `19n` Threshold (`n = 1 → ∞`)**: `2 * 3^(19*n) < 2^(31*n + 1)` for every `n ≥ 1`. -/
theorem block19n_threshold_exact (n : ℕ) (hn : 1 ≤ n) :
    2 * 3 ^ (19 * n) < 2 ^ (31 * n + 1) := by
  have h19 : 3 ^ 19 < 2 ^ 31 := by norm_num
  have hpow : (3 ^ 19) ^ n < (2 ^ 31) ^ n := Nat.pow_lt_pow_left h19 (by omega)
  have hmul : 2 ^ (31 * n + 1) = 2 * 2 ^ (31 * n) := by
    rw [pow_add, pow_one, mul_comm]
  rw [hmul, pow_mul, pow_mul]
  exact Nat.mul_lt_mul_of_pos_left hpow (by norm_num)

/-- **Universal `19n` (`n = 1 → ∞`) Multi-Block Linear Drop**:
    Replaces finite `j = 1..6` block tables with inductive `19n` valuation-quota descent. -/
theorem not_ghostSurvives_of_19n_linear_drop {x n : ℕ}
    (hx : Odd x) (hn : 1 ≤ n) (h_large : 3 ^ (19 * n) ≤ x)
    (hnu : 31 * n + 1 ≤ cumNu2 x (19 * n)) :
    ¬ ghostSurvives x := by
  intro hsurv
  exact hsurv ⟨19 * n, syracuseIter_lt_of_two_mul_three_pow_lt
    hx h_large (block19n_threshold_exact n hn) hnu⟩

end BealeCollatz.MultiBlockLinearDrop
