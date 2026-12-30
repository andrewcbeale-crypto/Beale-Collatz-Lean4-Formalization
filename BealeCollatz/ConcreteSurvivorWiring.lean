import BealeCollatz.Theorem115a

namespace BealeCollatz.ConcreteSurvivorWiring

open BealeCollatz BealeCollatz.TrustedCore

lemma collatzIter_add : ∀ (a b x : ℕ),
    collatzIter (a + b) x = collatzIter a (collatzIter b x)
  | a, 0, x => by simp [collatzIter]
  | a, b + 1, x => by
    rw [← Nat.add_assoc, collatzIter, collatzIter, collatzIter_add a b (collatz x)]

lemma collatzIter_succ_outer (k x : ℕ) :
    collatzIter (k + 1) x = collatz (collatzIter k x) := by
  have h1 : k + 1 = 1 + k := by ring
  rw [h1, collatzIter_add 1 k x]
  simp [collatzIter]

theorem syracuseOdd_eq_collatzIter (x : ℕ) (hx : Odd x) :
    syracuseOdd x = collatzIter (1 + nu2 (3 * x + 1)) x := by
  have hodd_mod : x % 2 = 1 := Nat.odd_iff.mp hx
  have hspec := (syracuseOdd_spec x hx).2
  have hstep1 : collatzIter 1 x = 3 * x + 1 := by
    simp [collatzIter, collatz, hodd_mod]
  have hdiv : ∀ (k m : ℕ), 2 ^ k ∣ m → collatzIter k m = m / 2 ^ k := by
    intro k
    induction k with
    | zero => intro m _; simp [collatzIter]
    | succ k ih =>
      intro m hdv
      have h2 : 2 ∣ m := dvd_trans ⟨2 ^ k, by rw [pow_succ, mul_comm]⟩ hdv
      have heven_m : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      have hsub : 2 ^ k ∣ m / 2 := by
        rcases hdv with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc] at hc
        omega
      have hstep_m : collatzIter (k + 1) m = collatzIter k (m / 2) := by
        simp [collatzIter, collatz, heven_m]
      rw [hstep_m, ih (m / 2) hsub, Nat.div_div_eq_div_mul, ← pow_succ']
  have hdvd_nu : 2 ^ nu2 (3 * x + 1) ∣ 3 * x + 1 := ⟨syracuseOdd x, by linarith⟩
  have hadd : 1 + nu2 (3 * x + 1) = nu2 (3 * x + 1) + 1 := by ring
  rw [hadd, collatzIter_add (nu2 (3 * x + 1)) 1 x, hstep1, hdiv _ _ hdvd_nu]
  exact Nat.div_eq_of_eq_mul_left (by positivity) hspec.symm

lemma odd_syracuseIter (n : ℕ) (hx : Odd n) : ∀ k : ℕ, Odd (syracuseIter k n)
  | 0 => hx
  | k + 1 => odd_syracuseIter (syracuseOdd n) (syracuseOdd_spec n hx).1 k

lemma syracuseIter_succ_outer : ∀ (m n : ℕ),
    syracuseIter (m + 1) n = syracuseOdd (syracuseIter m n)
  | 0, n => rfl
  | m + 1, n => syracuseIter_succ_outer m (syracuseOdd n)

theorem syracuseIter_eq_collatzIter (n S : ℕ) (hx : Odd n) :
    syracuseIter S n = collatzIter (S + cumNu2 n S) n := by
  induction S with
  | zero => simp [syracuseIter, cumNu2]
  | succ m ih =>
    have h_odd_m : Odd (syracuseIter m n) := odd_syracuseIter n hx m
    have h_step : syracuseIter (m + 1) n = syracuseOdd (syracuseIter m n) :=
      syracuseIter_succ_outer m n
    have h_nu : cumNu2 n (m + 1) = cumNu2 n m + nu2 (3 * syracuseIter m n + 1) := rfl
    have h_idx : m + 1 + cumNu2 n (m + 1) =
        (1 + nu2 (3 * syracuseIter m n + 1)) + (m + cumNu2 n m) := by
      rw [h_nu]; ring
    rw [h_step, h_idx, collatzIter_add, ← ih, syracuseOdd_eq_collatzIter _ h_odd_m]

end BealeCollatz.ConcreteSurvivorWiring