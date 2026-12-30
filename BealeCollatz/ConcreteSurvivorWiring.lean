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

/-- A single odd Syracuse step `syracuseOdd x` equals `collatzIter (1 + nu2 (3*x + 1)) x`. -/
lemma syracuseOdd_eq_collatzIter (x : Γäò) (hx : Odd x) :
    syracuseOdd x = collatzIter (1 + nu2 (3 * x + 1)) x := by
  have hodd_mod : x % 2 = 1 := Nat.odd_iff.mp hx
  have hne : 3 * x + 1 Γëá 0 := by omega
  have hspec := (syracuseOdd_spec x hx).2
  -- First Collatz step on odd `x` produces `3 * x + 1`
  have hstep1 : collatzIter 1 x = 3 * x + 1 := by
    simp [collatzIter, collatz, hodd_mod]
  -- Dividing an even number by `2^k` via `k` Collatz steps
  have hdiv : ΓêÇ k m : Γäò, 2 ^ k Γêú m ΓåÆ collatzIter k m = m / 2 ^ k := by
    intro k
    induction k with
    | zero => intro m _; simp [collatzIter]
    | succ k ih =>
      intro m hdv
      have h2 : 2 Γêú m := dvd_trans Γƒ¿2 ^ k, by rw [pow_succ']Γƒ⌐ hdv
      have heven : m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
      have hsub : 2 ^ k Γêú m / 2 := by
        rcases hdv with Γƒ¿c, hcΓƒ⌐
        refine Γƒ¿c, ?_Γƒ⌐
        rw [hc, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [trusted_collatzIter_succ]
      unfold collatz
      rw [if_pos heven, ih (m / 2) hsub, Nat.div_div_eq_div_mul, ΓåÉ pow_succ']
  have hdvd_nu : 2 ^ nu2 (3 * x + 1) Γêú 3 * x + 1 := by
    unfold nu2
    rw [if_neg hne]
    exact pow_padicValNat_dvd
  have hadd : 1 + nu2 (3 * x + 1) = nu2 (3 * x + 1) + 1 := Nat.add_comm 1 _
  rw [hadd, trusted_collatzIter_add, hstep1, hdiv _ _ hdvd_nu]
  rfl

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
    rw [h_step, h_idx, trusted_collatzIter_add, ΓåÉ ih, syracuseOdd_eq_collatzIter _ h_odd_S]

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
