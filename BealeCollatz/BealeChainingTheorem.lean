import BealeCollatz.ConcreteSurvivorWiring

namespace BealeCollatz.BealeChainingTheorem

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring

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
  have hodd_s : Odd (syracuseIter s x) := by
    induction s with
    | zero => exact hx
    | succ s ih =>
      simp only [syracuseIter]
      exact (syracuseOdd_spec (syracuseIter s x) ih).1
  simp only [syracuseIter] at hmod
  exact no_syracuseOdd_eq_three_mul (syracuseIter s x)
    (syracuseOdd (syracuseIter s x) / 3) hodd_s (by omega)

/-- **Beale Chaining Law 6 (Post-Step-1 Mod-6 Sieve, `2/6` Active Space)**:
For every odd starting number `x` and every step `s + 1` (`s ≥ 0`), the iterate
must satisfy `syracuseIter (s + 1) x % 6 = 1 ∨ syracuseIter (s + 1) x % 6 = 5`. -/
theorem syracuseIter_succ_mod_six (x s : ℕ) (hx : Odd x) :
    syracuseIter (s + 1) x % 6 = 1 ∨ syracuseIter (s + 1) x % 6 = 5 := by
  have hodd_next : Odd (syracuseIter (s + 1) x) := by
    induction s with
    | zero => exact (syracuseOdd_spec x hx).1
    | succ s ih =>
      simp only [syracuseIter]
      exact (syracuseOdd_spec (syracuseIter (s + 1) x) ih).1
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

end BealeCollatz.BealeChainingTheorem