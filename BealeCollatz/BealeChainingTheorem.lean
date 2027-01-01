import BealeCollatz.ConcreteSurvivorWiring

namespace BealeCollatz.BealeChainingTheorem

open BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring

/-- **Beale Chaining Law 1 (Divisible-by-3 Origin Uniqueness)**:
No odd Syracuse step can ever land on a multiple of `3`, so `x ≡ 0 (mod 3)`
can only appear once at the very start of a Syracuse chain. -/
theorem no_syracuseOdd_eq_three_mul (y k : ℕ) (hy : Odd y) :
    syracuseOdd y ≠ 3 * k := by
  intro heq
  have hspec := (syracuseOdd_spec y hy).2
  rw [heq] at hspec
  have h3dvd : 3 ∣ 3 * y + 1 := ⟨2 ^ nu2 (3 * y + 1) * k, by linarith⟩
  omega

/-- **Beale Chaining Law 2 (Terminal `4x + 1` Chain-Merge Identity)**:
For every `x ≥ 1`, `3 * (4 * x + 1) + 1 = 4 * (3 * x + 1)`, so `nu2` increases by `2`
and `syracuseOdd (4 * x + 1) = syracuseOdd x` across all integers `1` to `∞`. -/
theorem syracuseOdd_four_mul_add_one (x : ℕ) (hx : 1 ≤ x) :
    nu2 (3 * (4 * x + 1) + 1) = nu2 (3 * x + 1) + 2 ∧
    syracuseOdd (4 * x + 1) = syracuseOdd x := by
  have hne : 3 * x + 1 ≠ 0 := by omega
  have h4eq : 3 * (4 * x + 1) + 1 = 2 ^ 2 * (3 * x + 1) := by ring
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnu : nu2 (3 * (4 * x + 1) + 1) = nu2 (3 * x + 1) + 2 := by
    unfold nu2
    rw [h4eq, if_neg (by positivity), if_neg hne,
        padicValNat.mul (by norm_num) hne, padicValNat.prime_pow 2]
    ring
  refine ⟨hnu, ?_⟩
  unfold syracuseOdd
  rw [hnu, h4eq, pow_add, mul_comm (2 ^ nu2 (3 * x + 1)) (2 ^ 2)]
  exact Nat.mul_div_mul_left (3 * x + 1) (2 ^ nu2 (3 * x + 1)) (by norm_num)

/-- **Beale Chaining Law 3 (`x ≡ 5 mod 16` Four-Fall Terminal Sink)**:
Every integer congruent to `5 (mod 16)` triggers at least `4` consecutive divisions by `2`. -/
theorem mod16_eq5_four_falls (x : ℕ) (hmod : x % 16 = 5) :
    4 ≤ nu2 (3 * x + 1) := by
  have hfact : 3 * x + 1 = 2 ^ 4 * (3 * (x / 16) + 1) := by omega
  have hq : 3 * (x / 16) + 1 ≠ 0 := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold nu2
  rw [hfact, if_neg (by positivity), padicValNat.mul (by norm_num) hq, padicValNat.prime_pow 4]
  omega

/-- **Beale Chaining Law 4 (`x ≡ 13 mod 16` Middle `÷ 8` Collapse)**:
Every interior node congruent to `13 (mod 16)` divides cleanly by `8` (`3 ≤ nu2`). -/
theorem mod16_eq13_three_falls (x : ℕ) (hmod : x % 16 = 13) :
    3 ≤ nu2 (3 * x + 1) := by
  have hfact : 3 * x + 1 = 2 ^ 3 * (6 * (x / 16) + 5) := by omega
  have hq : 6 * (x / 16) + 5 ≠ 0 := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold nu2
  rw [hfact, if_neg (by positivity), padicValNat.mul (by norm_num) hq, padicValNat.prime_pow 3]
  omega


/-- **Beale Chaining Law 5 (Permanent Post-Step-1 Mod-3 Exclusion, `∀ s ≥ 0`, `∀ x` odd)**:
After the first accelerated Syracuse step (`s + 1`), no trajectory for any odd starting
number `x` (no matter how large) can ever land on a multiple of `3`. -/
theorem syracuseIter_succ_mod_three_ne_zero (x s : ℕ) (hx : Odd x) :
    syracuseIter (s + 1) x % 3 ≠ 0 := by
  intro hmod
  have hodd_s : Odd (syracuseIter s x) := odd_syracuseIter s x hx
  rw [syracuseIter_succ_comm] at hmod
  exact no_syracuseOdd_eq_three_mul (syracuseIter s x)
    (syracuseOdd (syracuseIter s x) / 3) hodd_s (by omega)

/-- **Beale Chaining Law 6 (Post-Step-1 Mod-6 Sieve, `2/6` Active Space)**:
For every odd starting number `x` and every step `s + 1` (`s ≥ 0`), the iterate
must satisfy `syracuseIter (s + 1) x % 6 = 1 ∨ syracuseIter (s + 1) x % 6 = 5`. -/
theorem syracuseIter_succ_mod_six (x s : ℕ) (hx : Odd x) :
    syracuseIter (s + 1) x % 6 = 1 ∨ syracuseIter (s + 1) x % 6 = 5 := by
  have hodd_next : Odd (syracuseIter (s + 1) x) := odd_syracuseIter (s + 1) x hx
  have hmod2 : syracuseIter (s + 1) x % 2 = 1 := Nat.odd_iff.mp hodd_next
  have hmod3 : syracuseIter (s + 1) x % 3 ≠ 0 := syracuseIter_succ_mod_three_ne_zero x s hx
  omega

/-- **Beale Chaining Law 7 (Climbing Post-Step-1 Mod-12 Sieve, `2/12` Active Space)**:
Any post-step-1 iterate in the `3 (mod 4)` climbing lane (`y % 4 = 3`) is restricted
to just `7 (mod 12)` or `11 (mod 12)` (`1/6` of all integers). -/
theorem post_step1_climbing_mod_twelve (x s : ℕ) (hx : Odd x)
    (hclimb : syracuseIter (s + 1) x % 4 = 3) :
    syracuseIter (s + 1) x % 12 = 7 ∨ syracuseIter (s + 1) x % 12 = 11 := by
  have h6 := syracuseIter_succ_mod_six x s hx
  omega

/-- **Beale Chaining Law 8 (Backward Odd Predecessor Existence for `x % 3 ≠ 0`)**:
Every odd integer `x` not divisible by `3` (`x % 3 = 1` or `x % 3 = 2`) has an explicit
odd predecessor `y` (`syracuseOdd y = x`), proving only `x % 3 = 0` can be a chain head. -/
theorem exists_odd_pred_of_mod_three_ne_zero (x : ℕ) (hx : Odd x) (h3 : x % 3 ≠ 0) :
    ∃ y : ℕ, Odd y ∧ syracuseOdd y = x := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h1 : x % 3 = 1
  · refine ⟨(4 * x - 1) / 3, ?_, ?_⟩
    · have hmod2 : ((4 * x - 1) / 3) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hmod2
    · have hy_eq : 3 * ((4 * x - 1) / 3) + 1 = 2 ^ 2 * x := by omega
      have hx_ne : x ≠ 0 := Nat.odd_pos.mp hx |>.ne'
      have hnu : nu2 (3 * ((4 * x - 1) / 3) + 1) = 2 := by
        unfold nu2
        rw [hy_eq, if_neg (by positivity), padicValNat.mul (by norm_num) hx_ne,
            padicValNat.prime_pow 2, padicValNat_of_not_dvd (by omega)]
        ring
      unfold syracuseOdd
      rw [hnu, hy_eq]
      exact Nat.mul_div_cancel_left x (by norm_num)
  · refine ⟨(2 * x - 1) / 3, ?_, ?_⟩
    · have hmod2 : ((2 * x - 1) / 3) % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hmod2
    · have hy_eq : 3 * ((2 * x - 1) / 3) + 1 = 2 ^ 1 * x := by omega
      have hx_ne : x ≠ 0 := Nat.odd_pos.mp hx |>.ne'
      have hnu : nu2 (3 * ((2 * x - 1) / 3) + 1) = 1 := by
        unfold nu2
        rw [hy_eq, if_neg (by positivity), padicValNat.mul (by norm_num) hx_ne,
            padicValNat.prime_pow 1, padicValNat_of_not_dvd (by omega)]
        ring
      unfold syracuseOdd
      rw [hnu, hy_eq]
      exact Nat.mul_div_cancel_left x (by norm_num)

/-- **Beale Chaining Law 9 (Terminal `5 (mod 16)` Direct Collapse into `1`)**:
`syracuseOdd 5 = 1`, and every `16 * k + 5` merges immediately into `4 * k + 1`. -/
theorem syracuseOdd_five_eq_one : syracuseOdd 5 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h16 : 3 * 5 + 1 = 2 ^ 4 := by norm_num
  have hnu : nu2 (3 * 5 + 1) = 4 := by
    unfold nu2
    rw [h16, if_neg (by norm_num), padicValNat.prime_pow 4]
  unfold syracuseOdd
  rw [hnu, h16]
  norm_num

theorem syracuseOdd_sixteen_mul_add_five (k : ℕ) :
    syracuseOdd (16 * k + 5) = syracuseOdd (4 * k + 1) := by
  have heq : 16 * k + 5 = 4 * (4 * k + 1) + 1 := by ring
  rw [heq]
  exact (syracuseOdd_four_mul_add_one (4 * k + 1) (by omega)).2

/-- **Beale Chaining Law 10 (Infinite Counterexample Chaining via `2^m · x`)**:
If even a single integer `x ≥ 1` fails to reach `1`, then `2^m · x` fails to reach `1`
for every `m ≥ 0`, yielding infinitely many counterexamples across all larger shells. -/
theorem pow_two_mul_not_reaches_one {x : ℕ} (hx : 1 ≤ x)
    (hfail : ¬ ∃ k : ℕ, collatzIter k x = 1) (m : ℕ) :
    ¬ ∃ k : ℕ, collatzIter k (2 ^ m * x) = 1 := by
  induction m with
  | zero => simpa using hfail
  | succ m ih =>
    rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [collatzIter] at hk
      have hpow : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
      nlinarith
    | succ k =>
      have heven : (2 ^ (m + 1) * x) % 2 = 0 := by
        rw [pow_succ, mul_assoc, mul_comm 2, mul_assoc]
        exact Nat.mul_mod_right 2 _
      have hdiv : 2 ^ (m + 1) * x / 2 = 2 ^ m * x := by
        rw [pow_succ, mul_assoc, mul_comm 2, mul_assoc]
        exact Nat.mul_div_right _ (by norm_num)
      simp only [collatzIter, collatzStep, heven, ↓reduceIte, hdiv] at hk
      exact ih ⟨k, hk⟩

end BealeCollatz.BealeChainingTheorem
