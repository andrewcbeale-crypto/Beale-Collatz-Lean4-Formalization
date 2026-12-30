import BealeCollatz.Theorem115a
import BealeCollatz.ConcreteSurvivorWiring
namespace BealeCollatz.Step38LinearDrop
open BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring
lemma one_le_nu2_three_mul_add_one {y : ℕ} (hy : Odd y) : 1 ≤ nu2 (3 * y + 1) := by
  have heven : Even (3 * y + 1) := by obtain ⟨k, rfl⟩ := hy; exact ⟨3 * k + 2, by ring⟩
  have hne : 3 * y + 1 ≠ 0 := by omega
  have hdvd : 2 ∣ 3 * y + 1 := even_iff_two_dvd.mp heven
  unfold nu2
  rw [if_neg hne]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact one_le_padicValNat_of_dvd hne hdvd
lemma one_le_cumNu2_succ (n S : ℕ) (hn : Odd n) : 1 ≤ cumNu2 n (S + 1) := by
  have h_nu : cumNu2 n (S + 1) = cumNu2 n S + nu2 (3 * syracuseIter S n + 1) := rfl
  have hv : 1 ≤ nu2 (3 * syracuseIter S n + 1) := one_le_nu2_three_mul_add_one (odd_syracuseIter S n hn)
  omega
theorem two_pow_cumNu2_mul_syracuseIter_le (n S : ℕ) (hn : Odd n) :
    2 ^ cumNu2 n S * syracuseIter S n ≤ 3 ^ S * n + (3 ^ S - 1) * 2 ^ (cumNu2 n S - 1) := by
  induction S with
  | zero => simp [cumNu2, syracuseIter]
  | succ S ih =>
    have h_step : syracuseIter (S + 1) n = syracuseOdd (syracuseIter S n) := syracuseIter_succ_comm S n
    have h_nu : cumNu2 n (S + 1) = cumNu2 n S + nu2 (3 * syracuseIter S n + 1) := rfl
    have h_odd_S : Odd (syracuseIter S n) := odd_syracuseIter S n hn
    have hv1 : 1 ≤ nu2 (3 * syracuseIter S n + 1) := one_le_nu2_three_mul_add_one h_odd_S
    have h_spec := (syracuseOdd_spec (syracuseIter S n) h_odd_S).2
    have h_mul : 2 ^ cumNu2 n (S + 1) * syracuseIter (S + 1) n = 2 ^ cumNu2 n S * (3 * syracuseIter S n + 1) := by
      rw [h_step, h_nu, pow_add, mul_assoc, h_spec]
    rw [h_mul]
    have h_three_pos : 1 ≤ 3 ^ S := Nat.one_le_pow S 3 (by norm_num)
    have h_three_succ : 3 ^ (S + 1) - 1 = 3 * (3 ^ S - 1) + 2 := by
      rw [pow_succ]; omega
    by_cases hS0 : S = 0
    · subst hS0
      simp only [cumNu2, syracuseIter, pow_zero, one_mul, zero_add] at h_nu ⊢
      have h_pow_ge : 1 ≤ 2 ^ (nu2 (3 * n + 1) - 1) := Nat.one_le_two_pow
      omega
    · obtain ⟨S', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS0
      have hQ1 : 1 ≤ cumNu2 n (S' + 1) := one_le_cumNu2_succ n S' hn
      have h_pow_split : 2 ^ cumNu2 n (S' + 1) = 2 * 2 ^ (cumNu2 n (S' + 1) - 1) := by
        have h_eq : cumNu2 n (S' + 1) = (cumNu2 n (S' + 1) - 1) + 1 := by omega
        conv_lhs => rw [h_eq, pow_succ]; ring
      have h_pow_mono : 2 ^ (cumNu2 n (S' + 1) - 1) ≤ 2 ^ (cumNu2 n (S' + 1 + 1) - 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        omega
      calc 2 ^ cumNu2 n (S' + 1) * (3 * syracuseIter (S' + 1) n + 1)
        _ = 3 * (2 ^ cumNu2 n (S' + 1) * syracuseIter (S' + 1) n) + 2 ^ cumNu2 n (S' + 1) := by ring
        _ ≤ 3 * (3 ^ (S' + 1) * n + (3 ^ (S' + 1) - 1) * 2 ^ (cumNu2 n (S' + 1) - 1)) + 2 ^ cumNu2 n (S' + 1) := by
            have := Nat.mul_le_mul_left 3 ih; omega
        _ = 3 ^ (S' + 1 + 1) * n + (3 * (3 ^ (S' + 1) - 1) + 2) * 2 ^ (cumNu2 n (S' + 1) - 1) := by
            rw [h_pow_split, pow_succ (3 ^ (S' + 1))]; ring
        _ = 3 ^ (S' + 1 + 1) * n + (3 ^ (S' + 1 + 1) - 1) * 2 ^ (cumNu2 n (S' + 1) - 1) := by
            rw [h_three_succ]
        _ ≤ 3 ^ (S' + 1 + 1) * n + (3 ^ (S' + 1 + 1) - 1) * 2 ^ (cumNu2 n (S' + 1 + 1) - 1) := by
            have := Nat.mul_le_mul_left (3 ^ (S' + 1 + 1) - 1) h_pow_mono; omega
theorem syracuseIter38_lt_of_cumNu2_ge_62 {n : ℕ} (hn : Odd n) (hn2 : 2 ≤ n) (hnu : 62 ≤ cumNu2 n 38) :
    syracuseIter 38 n < n := by
  have h_bound := two_pow_cumNu2_mul_syracuseIter_le n 38 hn
  have h_pow62 : 2 ^ 62 ≤ 2 ^ cumNu2 n 38 := Nat.pow_le_pow_right (by norm_num) hnu
  have h_pow_half : 2 ^ (cumNu2 n 38 - 1) * 2 = 2 ^ cumNu2 n 38 := by
    have h_eq : cumNu2 n 38 = (cumNu2 n 38 - 1) + 1 := by omega
    conv_rhs => rw [h_eq, pow_succ]
  have h_double : 2 ^ cumNu2 n 38 * (2 * syracuseIter 38 n) ≤ 2 * 3 ^ 38 * n + (3 ^ 38 - 1) * 2 ^ cumNu2 n 38 := by
    nlinarith
  have h_gap : 3 ^ 38 - 1 + 2 * (2 * 3 ^ 38) < 2 * 2 ^ 62 := by norm_num
  have h_n_step : (3 ^ 38 - 1) + 2 * (2 * 3 ^ 38) < 2 * 2 ^ cumNu2 n 38 := by omega
  have h_mul_n : (3 ^ 38 - 1) * n + 2 * 3 ^ 38 * (2 * n) < 2 ^ cumNu2 n 38 * (2 * n) := by
    nlinarith
  have h_strict : 2 * 3 ^ 38 * n + (3 ^ 38 - 1) * 2 ^ cumNu2 n 38 < 2 ^ cumNu2 n 38 * (2 * n) := by
    have h_2pow : 2 ^ 62 ≤ 2 ^ cumNu2 n 38 := h_pow62
    have h_c1 : (3 ^ 38 - 1) < 2 * (2 ^ cumNu2 n 38 - 2 * 3 ^ 38) := by omega
    nlinarith
  have h_lt_mul : 2 ^ cumNu2 n 38 * (2 * syracuseIter 38 n) < 2 ^ cumNu2 n 38 * (2 * n) :=
    lt_of_le_of_lt h_double h_strict
  nlinarith
  have h_num : 2 * 3 ^ 38 < 2 ^ 62 := by norm_num
  have h_gap : 3 ^ 38 - 1 < 2 * (2 ^ 62 - 2 * 3 ^ 38) := by norm_num
  nlinarith
theorem not_ghostSurvives_of_mod_2_pow_63_cumNu2_62 {n r : ℕ} (hr : Odd r) (hn2 : 2 ≤ n)
    (hnu : cumNu2 r 38 = 62) (h_cong : n % 2 ^ 63 = r % 2 ^ 63) :
    ¬ ghostSurvives n := by
  have h_mod1 : n % 2 ^ (1 + cumNu2 r 38) = r % 2 ^ (1 + cumNu2 r 38) := by
    rw [hnu]; exact h_cong
  have h_nu_n : cumNu2 n 38 = 62 := by
    rw [← hnu]; exact (theorem_115a_cumNu2_congr_two_pow n r 38 hr h_mod1).1
  have hn_odd : Odd n := by
    have h_mod2 : n % 2 = r % 2 := by omega
    exact Nat.odd_iff.mpr (by rw [h_mod2]; exact Nat.odd_iff.mp hr)
  intro hsurv
  exact hsurv ⟨38, syracuseIter38_lt_of_cumNu2_ge_62 hn_odd hn2 (by omega)⟩
end BealeCollatz.Step38LinearDrop
