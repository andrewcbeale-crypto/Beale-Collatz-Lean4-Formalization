import BealeCollatz.Step38LinearDrop
namespace BealeCollatz.MultiBlockLinearDrop
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring BealeCollatz.Step38LinearDrop
theorem syracuseIter_lt_of_two_mul_three_pow_lt {n S Q : ℕ}
    (hn : Odd n) (hn2 : 2 ≤ n) (h_thresh : 2 * 3 ^ S < 2 ^ Q) (hnu : Q ≤ cumNu2 n S) :
    syracuseIter S n < n := by
  have h_bound := two_pow_cumNu2_mul_syracuseIter_le n S hn
  have h_powQ : 2 ^ Q ≤ 2 ^ cumNu2 n S := Nat.pow_le_pow_right (by norm_num) hnu
  have h_pow_half : 2 ^ (cumNu2 n S - 1) * 2 = 2 ^ cumNu2 n S := by
    have h_eq : cumNu2 n S = (cumNu2 n S - 1) + 1 := by omega
    conv_rhs => rw [h_eq, pow_succ]
  have h_double : 2 ^ cumNu2 n S * (2 * syracuseIter S n) ≤ 2 * 3 ^ S * n + (3 ^ S - 1) * 2 ^ cumNu2 n S := by
    nlinarith
  nlinarith
theorem not_ghostSurvives_of_mod_two_pow_linear_drop {n r S Q : ℕ}
    (hr : Odd r) (hn2 : 2 ≤ n) (h_thresh : 2 * 3 ^ S < 2 ^ Q)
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
  exact hsurv ⟨S, syracuseIter_lt_of_two_mul_three_pow_lt hn_odd hn2 h_thresh (by omega)⟩
theorem block19_thresholds_exact :
    2 * 3 ^ 19 < 2 ^ 32 ∧ 2 * 3 ^ 38 < 2 ^ 62 ∧ 2 * 3 ^ 57 < 2 ^ 92 ∧
    2 * 3 ^ 76 < 2 ^ 122 ∧ 2 * 3 ^ 95 < 2 ^ 152 ∧ 2 * 3 ^ 114 < 2 ^ 182 := by
  norm_num
theorem not_ghostSurvives_block19_j1_to_j6 {n : ℕ} (hn : Odd n) (hn2 : 2 ≤ n)
    (h_drop : 32 ≤ cumNu2 n 19 ∨ 62 ≤ cumNu2 n 38 ∨ 92 ≤ cumNu2 n 57 ∨
              122 ≤ cumNu2 n 76 ∨ 152 ≤ cumNu2 n 95 ∨ 182 ≤ cumNu2 n 114) :
    ¬ ghostSurvives n := by
  have ht := block19_thresholds_exact
  intro hsurv
  rcases h_drop with h1 | h2 | h3 | h4 | h5 | h6
  · exact hsurv ⟨19, syracuseIter_lt_of_two_mul_three_pow_lt hn hn2 ht.1 h1⟩
  · exact hsurv ⟨38, syracuseIter_lt_of_two_mul_three_pow_lt hn hn2 ht.2.1 h2⟩
  · exact hsurv ⟨57, syracuseIter_lt_of_two_mul_three_pow_lt hn hn2 ht.2.2.1 h3⟩
  · exact hsurv ⟨76, syracuseIter_lt_of_two_mul_three_pow_lt hn hn2 ht.2.2.2.1 h4⟩
  · exact hsurv ⟨95, syracuseIter_lt_of_two_mul_three_pow_lt hn hn2 ht.2.2.2.2.1 h5⟩
  · exact hsurv ⟨114, syracuseIter_lt_of_two_mul_three_pow_lt hn hn2 ht.2.2.2.2.2 h6⟩
end BealeCollatz.MultiBlockLinearDrop
