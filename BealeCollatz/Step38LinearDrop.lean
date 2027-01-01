import BealeCollatz.Theorem115a
import BealeCollatz.ConcreteSurvivorWiring

namespace BealeCollatz.Step38LinearDrop

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring

lemma one_le_nu2_three_mul_add_one {y : ℕ} (hy : Odd y) : 1 ≤ nu2 (3 * y + 1) := by
  have heven : Even (3 * y + 1) := by obtain ⟨k, rfl⟩ := hy; exact ⟨3 * k + 2, by ring⟩
  have hne : 3 * y + 1 ≠ 0 := by omega
  have hdvd : 2 ∣ 3 * y + 1 := even_iff_two_dvd.mp heven
  unfold nu2
  rw [if_neg hne]
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact one_le_padicValNat_of_dvd hne hdvd

theorem two_pow_cumNu2_mul_syracuseIter_le (n S : ℕ) (hn : Odd n) :
    2 ^ cumNu2 n S * syracuseIter S n ≤ 3 ^ S * n + (3 ^ S - 1) * 2 ^ (cumNu2 n S - 1) := by
  induction S with
  | zero => simp [cumNu2, syracuseIter]
  | succ S ih =>
    have h_step : syracuseIter (S + 1) n = syracuseOdd (syracuseIter S n) := syracuseIter_succ_comm S n
    have h_nu : cumNu2 n (S + 1) = cumNu2 n S + nu2 (3 * syracuseIter S n + 1) := rfl
    have h_odd_S : Odd (syracuseIter S n) := odd_syracuseIter S n hn
    have h_spec := (syracuseOdd_spec (syracuseIter S n) h_odd_S).2
    have h_mul : 2 ^ cumNu2 n (S + 1) * syracuseIter (S + 1) n = 2 ^ cumNu2 n S * (3 * syracuseIter S n + 1) := by
      rw [h_step, h_nu, pow_add, mul_assoc, h_spec]
    rw [h_mul]
    have h_three_pos : 1 ≤ 3 ^ S := Nat.one_le_pow S 3 (by norm_num)
    have h_three_succ : 3 ^ (S + 1) - 1 = 3 * (3 ^ S - 1) + 2 := by
      rw [pow_succ]; omega
    have h_pow_le : 2 ^ cumNu2 n S ≤ 2 * 2 ^ (cumNu2 n S - 1) := by
      by_cases h0 : cumNu2 n S = 0
      · simp [h0]
      · have h_eq : cumNu2 n S = (cumNu2 n S - 1) + 1 := by omega
        conv_lhs => rw [h_eq, pow_succ]
        omega
    have h_pow_mono : 2 ^ (cumNu2 n S - 1) ≤ 2 ^ (cumNu2 n (S + 1) - 1) := by
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    calc 2 ^ cumNu2 n S * (3 * syracuseIter S n + 1)
      _ = 3 * (2 ^ cumNu2 n S * syracuseIter S n) + 2 ^ cumNu2 n S := by ring
      _ ≤ 3 * (3 ^ S * n + (3 ^ S - 1) * 2 ^ (cumNu2 n S - 1)) + 2 * 2 ^ (cumNu2 n S - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left 3 ih) h_pow_le
      _ = 3 ^ (S + 1) * n + (3 * (3 ^ S - 1) + 2) * 2 ^ (cumNu2 n S - 1) := by
          rw [pow_succ' 3 S]; ring
      _ = 3 ^ (S + 1) * n + (3 ^ (S + 1) - 1) * 2 ^ (cumNu2 n S - 1) := by
          rw [h_three_succ]
      _ ≤ 3 ^ (S + 1) * n + (3 ^ (S + 1) - 1) * 2 ^ (cumNu2 n (S + 1) - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (3 ^ (S + 1) - 1) h_pow_mono) _

theorem syracuseIter38_lt_of_cumNu2_ge_62 {n : ℕ} (hn : Odd n) (h_large : 3 ^ 38 ≤ n)
    (hnu : 62 ≤ cumNu2 n 38) :
    syracuseIter 38 n < n := by
  have h_bound := two_pow_cumNu2_mul_syracuseIter_le n 38 hn
  have h_pow62 : 2 ^ 62 ≤ 2 ^ cumNu2 n 38 := Nat.pow_le_pow_right (by norm_num) hnu
  have h_pow_half : 2 ^ (cumNu2 n 38 - 1) * 2 = 2 ^ cumNu2 n 38 := by
    have h_eq : cumNu2 n 38 = (cumNu2 n 38 - 1) + 1 := by omega
    conv_rhs => rw [h_eq, pow_succ]
  have h_double : 2 ^ cumNu2 n 38 * (2 * syracuseIter 38 n) ≤
      2 * 3 ^ 38 * n + (3 ^ 38 - 1) * 2 ^ cumNu2 n 38 := by
    nlinarith
  have h_num : 2 * 3 ^ 38 < 2 ^ 62 := by norm_num
  have h_carry : (3 ^ 38 - 1) * 2 ^ cumNu2 n 38 < n * 2 ^ cumNu2 n 38 := by
    have h1 : 3 ^ 38 - 1 < n := by omega
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  have h_main : 2 * 3 ^ 38 * n < n * 2 ^ cumNu2 n 38 := by
    have h1 : 2 * 3 ^ 38 < 2 ^ cumNu2 n 38 := lt_of_lt_of_le h_num h_pow62
    have hpos : 0 < n := by positivity
    nlinarith
  have h_tot : 2 ^ cumNu2 n 38 * (2 * syracuseIter 38 n) < 2 ^ cumNu2 n 38 * (2 * n) := by
    linarith
  have h2 : 2 * syracuseIter 38 n < 2 * n := Nat.lt_of_mul_lt_mul_left h_tot
  omega

theorem not_ghostSurvives_of_mod_2_pow_63_cumNu2_62 {n r : ℕ} (hr : Odd r) (h_large : 3 ^ 38 ≤ n)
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
  exact hsurv ⟨38, syracuseIter38_lt_of_cumNu2_ge_62 hn_odd h_large (by omega)⟩

end BealeCollatz.Step38LinearDrop
