import BealeCollatz.ShellDefs
import BealeCollatz.ValuationInvariance

namespace BealeCollatz.ConcreteSurvivorWiring
open Classical
open BealeCollatz.ShellDefs

open BealeCollatz.TrustedCore BealeCollatz.ShellDefs

lemma syracuseIter_succ_comm (S n : ℕ) :
    TrustedCore.syracuseIter (S + 1) n = TrustedCore.syracuseOdd (TrustedCore.syracuseIter S n) := by
  induction S generalizing n with
  | zero => rfl
  | succ S ih => exact ih (TrustedCore.syracuseOdd n)

lemma odd_syracuseIter (S n : ℕ) (hn : Odd n) : Odd (TrustedCore.syracuseIter S n) := by
  induction S with
  | zero => exact hn
  | succ S ih =>
    rw [syracuseIter_succ_comm]
    exact (syracuseOdd_spec (TrustedCore.syracuseIter S n) ih).1

lemma syracuseIter_affine_le (x S : ℕ) (hx : Odd x) :
    TrustedCore.syracuseIter S x * 2 ^ cumNu2 x S ≤ 3 ^ S * x + (3 ^ S - 1) * 2 ^ cumNu2 x S := by
  induction S with
  | zero => simp [TrustedCore.syracuseIter, cumNu2]
  | succ S ih =>
    have hodd_S : Odd (TrustedCore.syracuseIter S x) := odd_syracuseIter S x hx
    have hstep := (syracuseOdd_spec (TrustedCore.syracuseIter S x) hodd_S).2
    have hcum : cumNu2 x (S + 1) = cumNu2 x S + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S x + 1) := rfl
    rw [syracuseIter_succ_comm, hcum, pow_add, ← mul_assoc, mul_comm (TrustedCore.syracuseOdd _) (2 ^ cumNu2 x S)]
    have hcomm : 2 ^ cumNu2 x S * TrustedCore.syracuseOdd (TrustedCore.syracuseIter S x) *
        2 ^ TrustedCore.nu2 (3 * TrustedCore.syracuseIter S x + 1) =
        2 ^ cumNu2 x S * (2 ^ TrustedCore.nu2 (3 * TrustedCore.syracuseIter S x + 1) *
          TrustedCore.syracuseOdd (TrustedCore.syracuseIter S x)) := by ring
    rw [hcomm, hstep]
    have hpow_mul : 2 ^ cumNu2 x S ≤
        2 ^ cumNu2 x S * 2 ^ TrustedCore.nu2 (3 * TrustedCore.syracuseIter S x + 1) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have h3pow : 3 ^ (S + 1) = 3 * 3 ^ S := pow_succ' 3 S
    have h3pos : 1 ≤ 3 ^ S := Nat.one_le_pow S 3 (by norm_num)
    have h3succ : 3 ^ (S + 1) - 1 = 3 * (3 ^ S - 1) + 2 := by omega
    rw [h3succ, h3pow]
    calc
      2 ^ cumNu2 x S * (3 * TrustedCore.syracuseIter S x + 1)
          = 3 * (TrustedCore.syracuseIter S x * 2 ^ cumNu2 x S) + 2 ^ cumNu2 x S := by ring
      _ ≤ 3 * (3 ^ S * x + (3 ^ S - 1) * 2 ^ cumNu2 x S) + 2 ^ cumNu2 x S := by linarith
      _ = 3 * 3 ^ S * x + (3 * (3 ^ S - 1) + 1) * 2 ^ cumNu2 x S := by ring
      _ ≤ 3 * 3 ^ S * x + (3 * (3 ^ S - 1) + 2) * 2 ^ cumNu2 x S :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ 3 * 3 ^ S * x + (3 * (3 ^ S - 1) + 2) *
            (2 ^ cumNu2 x S * 2 ^ TrustedCore.nu2 (3 * TrustedCore.syracuseIter S x + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hpow_mul) _

private theorem beale_collatzIter_add (a b x : ℕ) :
    TrustedCore.collatzIter (a + b) x = TrustedCore.collatzIter a (TrustedCore.collatzIter b x) :=
  trusted_collatzIter_add a b x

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
      syracuseIter_succ_comm S n
    have h_nu : cumNu2 n (S + 1) =
        cumNu2 n S + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1) := rfl
    have h_odd_S : Odd (TrustedCore.syracuseIter S n) := odd_syracuseIter S n hn
    have h_idx : S + 1 + cumNu2 n (S + 1) =
        (1 + TrustedCore.nu2 (3 * TrustedCore.syracuseIter S n + 1)) + (S + cumNu2 n S) := by
      rw [h_nu]; ring
    rw [h_step, h_idx, beale_collatzIter_add, ← ih, syracuseOdd_eq_collatzIter _ h_odd_S]

/-- **Concrete Ghost-Survivor Predicate**:
    An integer `n` is a non-descending survivor if no accelerated Syracuse iterate
    `TrustedCore.syracuseIter S n` drops strictly below `n`. -/
def ghostSurvives (n : ℕ) : Prop :=
  ¬ ∃ S : ℕ, TrustedCore.syracuseIter S n < n

private lemma exists_syracuse_lt_of_collatz_lt :
    ∀ (j S n : ℕ), Odd n →
      TrustedCore.collatzIter j (TrustedCore.syracuseIter S n) < n →
      ∃ T : ℕ, TrustedCore.syracuseIter T n < n
  | 0, S, n, _, hlt => ⟨S, hlt⟩
  | j + 1, S, n, hn, hlt => by
    let y := TrustedCore.syracuseIter S n
    have hy_odd : Odd y := odd_syracuseIter S n hn
    have hstep1 : TrustedCore.collatzIter 1 y = 3 * y + 1 := by
      simpa [TrustedCore.collatzIter] using beale_collatzStep_odd y hy_odd
    have hspec : 2 ^ TrustedCore.nu2 (3 * y + 1) * TrustedCore.syracuseOdd y = 3 * y + 1 :=
      (syracuseOdd_spec y hy_odd).2
    have hdvd : 2 ^ TrustedCore.nu2 (3 * y + 1) ∣ 3 * y + 1 :=
      ⟨TrustedCore.syracuseOdd y, hspec.symm⟩
    have hpos_nu : 1 ≤ TrustedCore.nu2 (3 * y + 1) := by
      have h2 : 2 ^ 1 ∣ 3 * y + 1 := by have := Nat.odd_iff.mp hy_odd; omega
      have hne : 3 * y + 1 ≠ 0 := by omega
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      unfold TrustedCore.nu2; rw [if_neg hne]
      exact (padicValNat_dvd_iff_le hne).mp h2
    have hdiv_syr : TrustedCore.collatzIter (TrustedCore.nu2 (3 * y + 1)) (3 * y + 1) =
        TrustedCore.syracuseOdd y := by
      rw [beale_collatzIter_div_two_pow _ _ hdvd]
      exact Nat.div_eq_of_eq_mul_right (by positivity) hspec.symm
    by_cases hle : j + 1 ≤ 1 + TrustedCore.nu2 (3 * y + 1)
    · -- `collatzIter (j + 1) y` is `(3 * y + 1) / 2^j`, which is `≥ syracuseOdd y`
      have hge_syr : TrustedCore.syracuseOdd y ≤ TrustedCore.collatzIter (j + 1) y := by
        have h1 : TrustedCore.collatzIter (j + 1) y = TrustedCore.collatzIter j (3 * y + 1) := by
          rw [show j + 1 = j + 1 from rfl, beale_collatzIter_add j 1 y, hstep1]
        have hdvd_j : 2 ^ j ∣ 3 * y + 1 :=
          dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
        rw [h1, beale_collatzIter_div_two_pow j _ hdvd_j]
        have hpow_le : 2 ^ j ≤ 2 ^ TrustedCore.nu2 (3 * y + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h_eq : TrustedCore.syracuseOdd y = (3 * y + 1) / 2 ^ TrustedCore.nu2 (3 * y + 1) := by
          unfold TrustedCore.syracuseOdd; rfl
        rw [h_eq]
        exact Nat.div_le_div_left hpow_le (by positivity)
      have hsyr_lt : TrustedCore.syracuseIter (S + 1) n < n := by
        rw [syracuseIter_succ_comm S n]
        exact lt_of_le_of_lt hge_syr hlt
      exact ⟨S + 1, hsyr_lt⟩
    · -- `j + 1 > 1 + nu2 (3 * y + 1)`, so we advance to `syracuseIter (S + 1) n`
      push_neg at hle
      have hsplit_idx : j + 1 = (j - TrustedCore.nu2 (3 * y + 1)) + (TrustedCore.nu2 (3 * y + 1) + 1) := by
        omega
      have h_adv : TrustedCore.collatzIter (j + 1) y =
          TrustedCore.collatzIter (j - TrustedCore.nu2 (3 * y + 1)) (TrustedCore.syracuseIter (S + 1) n) := by
        rw [hsplit_idx, beale_collatzIter_add, beale_collatzIter_add, hstep1, hdiv_syr,
            syracuseIter_succ_comm S n]
      rw [h_adv] at hlt
      exact exists_syracuse_lt_of_collatz_lt (j - TrustedCore.nu2 (3 * y + 1)) (S + 1) n hn hlt

/-- Any strict `TrustedCore.collatzIter` drop implies `¬ ghostSurvives n` for odd `n`. -/
theorem not_ghostSurvives_of_collatz_lt {n j : ℕ} (hn : Odd n)
    (hlt : TrustedCore.collatzIter j n < n) : ¬ ghostSurvives n := by
  intro hsurv
  exact hsurv (exists_syracuse_lt_of_collatz_lt j 0 n hn hlt)

/-- **Key 2 Unconditional Descent Bridge (`0 sorry`)**: -/
theorem not_ghostSurvives_descends (n : ℕ) (_hn : 2 ^ 71 ≤ n) (hodd : n % 2 = 1)
    (hnsurv : ¬ ghostSurvives n) :
    ∃ m : ℕ, m < n ∧ 1 ≤ m ∧ ∃ j : ℕ, TrustedCore.collatzIter j n = m := by
  unfold ghostSurvives at hnsurv
  push_neg at hnsurv
  obtain ⟨S, hlt⟩ := hnsurv
  have hn_odd : Odd n := Nat.odd_iff.mpr hodd
  have hm_odd : Odd (TrustedCore.syracuseIter S n) := odd_syracuseIter S n hn_odd
  have hm_pos : 1 ≤ TrustedCore.syracuseIter S n := by
    rcases hm_odd with ⟨k, hk⟩
    omega
  refine ⟨TrustedCore.syracuseIter S n, hlt, hm_pos, S + cumNu2 n S, ?_⟩
  exact (syracuseIter_eq_collatzIter S n hn_odd).symm

end BealeCollatz.ConcreteSurvivorWiring
