import BealeCollatz.TrustedCore

namespace BealeCollatz.ConcreteSurvivorWiring

open BealeCollatz BealeCollatz.TrustedCore

lemma collatzIter_add_left : ∀ (a b x : ℕ),
    collatzIter (a + b) x = collatzIter a (collatzIter b x)
  | 0, b, x => by simp [collatzIter]
  | a + 1, b, x => by
    rw [Nat.add_right_comm, collatzIter, collatzIter, collatzIter_add_left a b x]

theorem syracuseOdd_eq_collatzIter (x : ℕ) (hx : Odd x) :
    syracuseOdd x = collatzIter (1 + nu2 (3 * x + 1)) x := by
  have hodd_mod : x % 2 = 1 := Nat.odd_iff.mp hx
  have heven : (3 * x + 1) % 2 = 0 := by omega
  have hne : 3 * x + 1 ≠ 0 := by omega
  have hspec := (syracuseOdd_spec x hx).2
  have hstep1 : collatzIter 1 x = 3 * x + 1 := by
    simp [collatzIter, collatzStep, hodd_mod]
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
        rw [show k + 1 = k + 1 from rfl, collatzIter_add_left k 1 m]
        simp [collatzIter, collatzStep, heven_m]
      rw [hstep_m, ih (m / 2) hsub, Nat.div_div_eq_div_mul, ← pow_succ']
  have hdvd_nu : 2 ^ nu2 (3 * x + 1) ∣ 3 * x + 1 := ⟨syracuseOdd x, by linarith⟩
  have hadd : 1 + nu2 (3 * x + 1) = nu2 (3 * x + 1) + 1 := by ring
  rw [hadd, collatzIter_add_left (nu2 (3 * x + 1)) 1 x, hstep1, hdiv _ _ hdvd_nu]
  exact Nat.div_eq_of_eq_mul_left (by positivity) hspec.symm

theorem syracuseIter_eq_collatzIter (n S : ℕ) (hx : Odd n) :
    syracuseIter S n = collatzIter (S + cumNu2 n S) n := by
  induction S with
  | zero => simp [syracuseIter, cumNu2, collatzIter]
  | succ S ih =>
    have h_odd_S : Odd (syracuseIter S n) := by
      induction S with
      | zero => exact hx
      | succ k ihk => simp only [syracuseIter]; exact (syracuseOdd_spec _ ihk).1
    have h_step : syracuseIter (S + 1) n = syracuseOdd (syracuseIter S n) := rfl
    have h_nu : cumNu2 n (S + 1) = cumNu2 n S + nu2 (3 * syracuseIter S n + 1) := rfl
    have h_idx : S + 1 + cumNu2 n (S + 1) =
        (1 + nu2 (3 * syracuseIter S n + 1)) + (S + cumNu2 n S) := by
      rw [h_nu]; ring
    rw [h_step, h_idx, collatzIter_add_left, ← ih, syracuseOdd_eq_collatzIter _ h_odd_S]

end BealeCollatz.ConcreteSurvivorWiring