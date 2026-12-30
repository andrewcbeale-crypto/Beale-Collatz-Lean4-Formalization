import BealeCollatz.ValuationInvariance
import BealeCollatz.GlobalClosureStatement

namespace BealeCollatz.ConcreteSurvivorWiring

open BealeCollatz.TrustedCore

private theorem beale_collatzIter_add (a b x : ℕ) :
    TrustedCore.collatzIter (a + b) x = TrustedCore.collatzIter a (TrustedCore.collatzIter b x) := by
  induction a with
  | zero => simp [TrustedCore.collatzIter]
  | succ a ih => simp [Nat.succ_add, TrustedCore.collatzIter, ih]

private theorem beale_collatzStep_odd (x : ℕ) (hx : Odd x) :
    TrustedCore.collatz x = 3 * x + 1 := by
  unfold TrustedCore.collatz
  have hmod : x % 2 = 1 := Nat.odd_iff.mp hx
  simp [hmod]

private theorem beale_collatzStep_even (x : ℕ) (he : Even x) :
    TrustedCore.collatz x = x / 2 := by
  unfold TrustedCore.collatz
  have hmod : x % 2 = 0 := Nat.even_iff.mp he
  simp [hmod]

private theorem beale_collatzIter_div_two_pow (k m : ℕ) (hdvd : 2 ^ k ∣ m) :
    TrustedCore.collatzIter k m = m / 2 ^ k := by
  induction k generalizing m with
  | zero => simp [TrustedCore.collatzIter]
  | succ k ih =>
    have hsplit : TrustedCore.collatzIter (k + 1) m =
        TrustedCore.collatzIter k (TrustedCore.collatzIter 1 m) :=
      beale_collatzIter_add k 1 m
    have h2 : 2 ∣ m := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) hdvd
    have heven : Even m := even_iff_two_dvd.mpr h2
    have hstep1 : TrustedCore.collatzIter 1 m = m / 2 := by
      simpa [TrustedCore.collatzIter] using beale_collatzStep_even m heven
    have hsub : 2 ^ k ∣ m / 2 := by
      rcases hdvd with ⟨q, rfl⟩
      rw [pow_succ'] at *
      have hmul : 2 * (2 ^ k * q) / 2 = 2 ^ k * q := Nat.mul_div_cancel_left _ (by norm_num)
      rw [mul_assoc, hmul]
      exact dvd_mul_right _ _
    rw [hsplit, hstep1, ih (m / 2) hsub, Nat.div_div_eq_div_mul, ← pow_succ']

lemma syracuseOdd_eq_collatzIter (x : ℕ) (hx : Odd x) :
    TrustedCore.syracuseOdd x =
      TrustedCore.collatzIter (1 + TrustedCore.nu2 (3 * x + 1)) x := by
  have hspec : 2 ^ TrustedCore.nu2 (3 * x + 1) * TrustedCore.syracuseOdd x = 3 * x + 1 :=
    (syracuseOdd_spec x hx).2
  have hdvd_nu : 2 ^ TrustedCore.nu2 (3 * x + 1) ∣ 3 * x + 1 :=
    ⟨TrustedCore.syracuseOdd x, hspec.symm⟩
  have hstep1 : TrustedCore.collatzIter 1 x = 3 * x + 1 := by
    simpa [TrustedCore.collatzIter] using beale_collatzStep_odd x hx
  have hadd : 1 + TrustedCore.nu2 (3 * x + 1) = TrustedCore.nu2 (3 * x + 1) + 1 :=
    Nat.add_comm 1 _
  have hdiv := beale_collatzIter_div_two_pow (TrustedCore.nu2 (3 * x + 1)) (3 * x + 1) hdvd_nu
  have hsyr : TrustedCore.syracuseOdd x = (3 * x + 1) / 2 ^ TrustedCore.nu2 (3 * x + 1) := by
    unfold TrustedCore.syracuseOdd; rfl
  rw [hsyr, hadd, beale_collatzIter_add, hstep1, hdiv]

lemma syracuseIter_eq_collatzIter (S n : ℕ) (hn : Odd n) :
    TrustedCore.syracuseIter S n = TrustedCore.collatzIter (S + cumNu2 n S) n := by
  induction S with
  | zero => simp [TrustedCore.syracuseIter, cumNu2, TrustedCore.collatzIter]
  | succ S ih =>
    have h_step : TrustedCore.syracuseIter (S + 1) n =
        TrustedCore.syracuseOdd (TrustedCore.syracuseIter S n) :=
      step38_syracuseIter_succ_comm S n
    have h_nu : cumNu2 n (S + 1) =
        cumNu2 n S + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1) := rfl
    have h_odd_S : Odd (TrustedCore.syracuseIter S n) := odd_syracuseIter S n hn
    have h_idx : S + 1 + cumNu2 n (S + 1) =
        (1 + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1)) + (S + cumNu2 n S) := by
      rw [h_nu]; ring
    rw [h_step, h_idx, beale_collatzIter_add, ← ih, syracuseOdd_eq_collatzIter _ h_odd_S]

/-- **Concrete Ghost-Survivor Predicate (`TrustedCore.collatzIter`)**: -/
def ghostSurvives (n : ℕ) : Prop :=
  ¬ ∃ j : ℕ, TrustedCore.collatzIter j n < n

/-- Any strict Syracuse drop implies `¬ ghostSurvives n`. -/
theorem not_ghostSurvives_of_syracuse_lt {n S : ℕ} (hn : Odd n)
    (hlt : TrustedCore.syracuseIter S n < n) : ¬ ghostSurvives n := by
  intro hsurv
  apply hsurv
  refine ⟨S + cumNu2 n S, ?_⟩
  rw [← syracuseIter_eq_collatzIter S n hn]
  exact hlt

/-- **Key 2 Unconditional Descent Bridge (`0 sorry`)**: -/
theorem not_ghostSurvives_descends (n : ℕ) (_hn : 2 ^ 71 ≤ n) (hodd : n % 2 = 1)
    (hnsurv : ¬ ghostSurvives n) :
    ∃ m : ℕ, m < n ∧ 1 ≤ m ∧ ∃ j : ℕ, TrustedCore.collatzIter j n = m := by
  unfold ghostSurvives at hnsurv
  push_neg at hnsurv
  obtain ⟨j, hlt⟩ := hnsurv
  have hm_pos : 1 ≤ TrustedCore.collatzIter j n := by
    have hn_pos : 1 ≤ n := by omega
    clear hlt
    induction j generalizing n with
    | zero => exact hn_pos
    | succ k ih =>
      simp only [TrustedCore.collatzIter]
      apply ih
      unfold TrustedCore.collatz
      split_ifs with hev <;> omega
  exact ⟨TrustedCore.collatzIter j n, hlt, hm_pos, j, rfl⟩

end BealeCollatz.ConcreteSurvivorWiring