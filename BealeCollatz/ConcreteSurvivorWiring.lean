import BealeCollatz.ValuationInvariance
import BealeCollatz.GlobalClosureStatement

/-!
# Key 2 Wiring: Concrete Ghost-Survivor Predicate & Trajectory Descent (`0 sorry`)

Eliminates two structural parameters (`survives` and `h_not_survives_descends`) from
`global_collatz_convergence_of_fejer_weyl` by instantiating:
1. `ghostSurvives n`: `┬¼ Γêâ S : Γäò, TrustedCore.syracuseIter S n < n` (the exact set of
   non-descending trajectories in a dyadic shell).
2. `not_ghostSurvives_descends`: proves unconditionally (`0 sorry`) that for every odd
   `n ΓëÑ 1` with `┬¼ ghostSurvives n`, there exists `1 Γëñ m < n` and `j : Γäò` such that
   `TrustedCore.collatzIter j n = m`.
-/

namespace BealeCollatz.ConcreteSurvivorWiring

open BealeCollatz.TrustedCore

private theorem beale_collatzIter_add (a b x : ℕ) :
    collatzIter (a + b) x = collatzIter a (collatzIter b x) := by
  induction a with
  | zero => simp [collatzIter]
  | succ a ih => simp [Nat.succ_add, collatzIter, ih]

private theorem beale_collatzStep_odd (x : ℕ) (hx : Odd x) :
    collatzStep x = 3 * x + 1 := by
  unfold collatzStep
  have hmod : x % 2 ≠ 0 := by
    rcases hx with ⟨m, rfl⟩
    omega
  exact if_neg hmod

private theorem beale_collatzStep_even (x : ℕ) (he : Even x) :
    collatzStep x = x / 2 := by
  unfold collatzStep
  have hmod : x % 2 = 0 := Nat.even_iff.mp he
  exact if_pos hmod

private theorem beale_collatzIter_div_two_pow (k m : ℕ) (hdvd : 2 ^ k ∣ m) :
    collatzIter k m = m / 2 ^ k := by
  induction k generalizing m with
  | zero => simp [collatzIter]
  | succ k ih =>
    have hsplit : collatzIter (k + 1) m = collatzIter k (collatzIter 1 m) :=
      beale_collatzIter_add k 1 m
    have h2 : 2 ∣ m := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd
    have heven : Even m := even_iff_two_dvd.mpr h2
    have hstep1 : collatzIter 1 m = m / 2 := by
      simpa [collatzIter] using beale_collatzStep_even m heven
    have hsub : 2 ^ k ∣ m / 2 := by
      rcases hdvd with ⟨q, rfl⟩
      rw [pow_succ'] at *
      have hmul : 2 * (2 ^ k * q) / 2 = 2 ^ k * q := Nat.mul_div_cancel_left _ (by norm_num)
      rw [mul_assoc, hmul]
      exact dvd_mul_right _ _
    rw [hsplit, hstep1, ih (m / 2) hsub, Nat.div_div_eq_div_mul, ← pow_succ']

/-- A single odd Syracuse step `syracuseOdd x` equals `collatzIter (1 + nu2 (3*x + 1)) x`. -/
lemma syracuseOdd_eq_collatzIter (x : ℕ) (hx : Odd x) :
    syracuseOdd x = collatzIter (1 + nu2 (3 * x + 1)) x := by
  have hspec : 2 ^ nu2 (3 * x + 1) * syracuseOdd x = 3 * x + 1 :=
    syracuseOdd_spec x hx
  have hdvd_nu : 2 ^ nu2 (3 * x + 1) ∣ 3 * x + 1 := ⟨syracuseOdd x, hspec⟩
  have hstep1 : collatzIter 1 x = 3 * x + 1 := by
    simpa [collatzIter] using beale_collatzStep_odd x hx
  have hadd : 1 + nu2 (3 * x + 1) = nu2 (3 * x + 1) + 1 := Nat.add_comm 1 _
  have hdiv := beale_collatzIter_div_two_pow (nu2 (3 * x + 1)) (3 * x + 1) hdvd_nu
  have hsyr : syracuseOdd x = (3 * x + 1) / 2 ^ nu2 (3 * x + 1) := by
    unfold syracuseOdd; rfl
  rw [hsyr, hadd, beale_collatzIter_add, hstep1, hdiv]
/-- Iterated Syracuse `syracuseIter S n` equals `collatzIter (S + cumNu2 n S) n`. -/
lemma syracuseIter_eq_collatzIter (S n : Γäò) (hn : Odd n) :
    syracuseIter S n = collatzIter (S + cumNu2 n S) n := by
  induction S with
  | zero => simp [syracuseIter, cumNu2, collatzIter]
  | succ S ih =>
    have h_step : syracuseIter (S + 1) n = syracuseOdd (syracuseIter S n) :=
      step38_syracuseIter_succ_comm S n
    have h_nu : cumNu2 n (S + 1) = cumNu2 n S + nu2 (3 * syracuseIter S n + 1) := rfl
    have h_odd_S : Odd (syracuseIter S n) := odd_syracuseIter S n hn
    have h_idx : S + 1 + cumNu2 n (S + 1) =
        (1 + nu2 (3 * syracuseIter S n + 1)) + (S + cumNu2 n S) := by
      rw [h_nu]; ring
    rw [h_step, h_idx, trusted_beale_collatzIter_add, ΓåÉ ih, syracuseOdd_eq_collatzIter _ h_odd_S]

/-- **Concrete Ghost-Survivor Predicate**:
An integer `n` is a non-descending survivor if no accelerated Syracuse iterate `syracuseIter S n`
drops strictly below `n`. -/
def ghostSurvives (n : Γäò) : Prop :=
  ┬¼ Γêâ S : Γäò, syracuseIter S n < n

/-- **Key 2 Unconditional Descent Bridge (`h_not_survives_descends` Discharged, `0 sorry`)**:
For every odd `n ΓëÑ 1` with `┬¼ ghostSurvives n`, produces an explicit smaller positive
Collatz iterate `1 Γëñ m < n` with `collatzIter j n = m`. -/
theorem not_ghostSurvives_descends (n : Γäò) (_hn : 2 ^ 71 Γëñ n) (hodd : n % 2 = 1)
    (hnsurv : ┬¼ ghostSurvives n) :
    Γêâ m : Γäò, m < n Γêº 1 Γëñ m Γêº Γêâ j : Γäò, collatzIter j n = m := by
  unfold ghostSurvives at hnsurv
  push_neg at hnsurv
  obtain Γƒ¿S, hltΓƒ⌐ := hnsurv
  have hn_odd : Odd n := Nat.odd_iff.mpr hodd
  have hm_odd : Odd (syracuseIter S n) := odd_syracuseIter S n hn_odd
  have hm_pos : 1 Γëñ syracuseIter S n := by
    rcases hm_odd with Γƒ¿k, hkΓƒ⌐
    omega
  refine Γƒ¿syracuseIter S n, hlt, hm_pos, S + cumNu2 n S, ?_Γƒ⌐
  exact (syracuseIter_eq_collatzIter S n hn_odd).symm

end BealeCollatz.ConcreteSurvivorWiring