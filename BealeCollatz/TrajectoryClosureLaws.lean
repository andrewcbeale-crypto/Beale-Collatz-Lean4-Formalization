import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import BealeCollatz.MultiBlockLinearDrop
import BealeCollatz.BealeMod6nCycleGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card

namespace BealeCollatz.TrajectoryClosureLaws

open BealeCollatz.TrustedCore BealeCollatz.ShellDefs

/-- Exact valuation `nu2 (2 * y) = 1` for every odd integer `y`. -/
lemma nu2_two_mul_odd (y : ℕ) (hy : Odd y) : nu2 (2 * y) = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hy_ne : y ≠ 0 := (Odd.pos hy).ne'
  have hnot2 : ¬ 2 ∣ y := by
    rcases hy with ⟨m, rfl⟩
    intro ⟨c, hc⟩
    have hmod : (2 * m + 1) % 2 = (2 * c) % 2 := congrArg (· % 2) hc
    simp at hmod
  unfold nu2
  rw [if_neg (by positivity), padicValNat.mul (by norm_num) hy_ne,
      padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd hnot2, add_zero]

/-- Single accelerated Syracuse step along a `3 (mod 4)` climbing spine `2^k * m - 1` (`k ≥ 2`). -/
lemma syracuseOdd_two_pow_mul_sub_one (k m : ℕ) (hk : 2 ≤ k) (hm : Odd m) :
    syracuseOdd (2 ^ k * m - 1) = 3 * 2 ^ (k - 1) * m - 1 := by
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
  have hk2 : k - 1 = (k - 2) + 1 := by
    have h1 : 1 ≤ k - 1 := Nat.le_sub_of_add_le (by linarith)
    exact (Nat.sub_add_cancel h1).symm
  have hm1 : 1 ≤ m := (Odd.pos hm).nat_succ_le
  have hp1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  have hge1 : 1 ≤ 2 ^ k * m := by
    rw [hk1, pow_succ']
    nlinarith
  have hge2 : 1 ≤ 3 * 2 ^ (k - 1) * m := by nlinarith
  have h3x1 : 3 * (2 ^ k * m - 1) + 1 = 2 * (3 * 2 ^ (k - 1) * m - 1) := by
    have hpow_eq : 2 ^ k * m = 2 * (2 ^ (k - 1) * m) := by
      conv_lhs => rw [hk1, pow_succ']
      ring
    zify [hge1, hge2] at hpow_eq ⊢
    linarith
  have hodd_next : Odd (3 * 2 ^ (k - 1) * m - 1) := by
    have hsplit : 3 * 2 ^ (k - 1) * m = 2 * (3 * 2 ^ (k - 2) * m) := by
      conv_lhs => rw [hk2, pow_succ']
      ring
    have hge3 : 1 ≤ 3 * 2 ^ (k - 2) * m := by nlinarith
    refine ⟨3 * 2 ^ (k - 2) * m - 1, ?_⟩
    zify [hge2, hge3] at hsplit ⊢
    linarith
  have hnu : nu2 (3 * (2 ^ k * m - 1) + 1) = 1 := by
    rw [h3x1]
    exact nu2_two_mul_odd _ hodd_next
  unfold syracuseOdd
  rw [hnu, h3x1, pow_one]
  exact Nat.mul_div_cancel_left _ (by norm_num)

/-- **Unconditional Climbing-Streak Exact Trajectory**:
Starting from `2^k * m - 1` (`Odd m`), the first `k - 1` accelerated Syracuse iterates
follow `3^j * 2^(k - j) * m - 1` deterministically. -/
theorem climbing_streak_exact_orbit (k m j : ℕ) (hm : Odd m) (hj : j + 1 ≤ k) :
    syracuseIter j (2 ^ k * m - 1) = 3 ^ j * 2 ^ (k - j) * m - 1 := by
  induction j with
  | zero => simp [syracuseIter]
  | succ j ih =>
    rw [BealeMod6nCycleGate.syracuseIter_succ_outer, ih (by linarith)]
    have hk_sub : 2 ≤ k - j := Nat.le_sub_of_add_le (by linarith)
    have hodd_j : Odd (3 ^ j * m) := Odd.mul (Odd.pow (by decide)) hm
    have hstep := syracuseOdd_two_pow_mul_sub_one (k - j) (3 ^ j * m) hk_sub hodd_j
    have hsub1 : (k - j) - 1 = k - (j + 1) := Nat.sub_sub k j 1
    have hmul_assoc : 3 ^ j * 2 ^ (k - j) * m = 2 ^ (k - j) * (3 ^ j * m) := by ring
    rw [hmul_assoc, hstep, hsub1, pow_succ']
    ring_nf

/-- **Unconditional Climbing-Streak Termination in a `1 (mod 4)` Drop**:
No trajectory can climb forever: after `k - 1` steps, `2^k * m - 1` is forced onto `1 (mod 4)`. -/
theorem climbing_streak_lands_mod_four_eq_one (k m : ℕ) (hk : 1 ≤ k) (hm : Odd m) :
    syracuseIter (k - 1) (2 ^ k * m - 1) % 4 = 1 := by
  have horb := climbing_streak_exact_orbit k m (k - 1) hm (by
    have hsub_add : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    linarith)
  have hsub : k - (k - 1) = 1 := Nat.sub_sub_self hk
  rw [horb, hsub, pow_one]
  have hodd_prod : Odd (3 ^ (k - 1) * m) := Odd.mul (Odd.pow (by decide)) hm
  rcases hodd_prod with ⟨q, hq⟩
  have hge : 1 ≤ 3 ^ (k - 1) * 2 * m := by
    have : 1 ≤ 3 ^ (k - 1) * m := (Odd.pos ⟨q, hq⟩).nat_succ_le
    linarith
  have heq4 : 3 ^ (k - 1) * 2 * m - 1 = 4 * q + 1 := by
    zify [hge]
    linarith
  rw [heq4]
  simp
/-- **Unconditional Climbing-Streak + Sink Strict Drop (`k = 1 → ∞`)**:
If `2^k * m - 1` (`k ≥ 1`, `Odd m`) hits a `1 (mod 4)` sink at step `k - 1` whose
valuation satisfies `2 * 3 ^ k ≤ 2 ^ nu2 (3 * syracuseIter (k - 1) (2^k * m - 1) + 1)`,
then step `k` drops strictly below `2^k * m - 1`. -/
theorem climbing_streak_sink_strict_drop (k m : ℕ) (hk : 1 ≤ k) (hm : Odd m)
    (hsink : 2 * 3 ^ k ≤ 2 ^ nu2 (3 * syracuseIter (k - 1) (2 ^ k * m - 1) + 1)) :
    syracuseIter k (2 ^ k * m - 1) < 2 ^ k * m - 1 := by
  set x := 2 ^ k * m - 1
  set y := syracuseIter (k - 1) x
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hm1 : 1 ≤ m := (Odd.pos hm).nat_succ_le
  have hy_eq : y = 3 ^ (k - 1) * 2 * m - 1 := by
    have horb := climbing_streak_exact_orbit k m (k - 1) hm (by linarith)
    have hsub : k - (k - 1) = 1 := Nat.sub_sub_self hk
    dsimp only [y, x]
    rw [horb, hsub, pow_one]
  have hodd_x : Odd x := by
    have hpow2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := MultiBlockLinearDrop.two_pow_le_two_pow hk
    have hge_x : 1 ≤ 2 ^ k * m := by nlinarith
    have hsplit : 2 ^ k * m = 2 * (2 ^ (k - 1) * m) := by
      conv_lhs => rw [hk1, pow_succ']
      ring
    have hge_half : 1 ≤ 2 ^ (k - 1) * m := by
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      nlinarith
    refine ⟨2 ^ (k - 1) * m - 1, ?_⟩
    dsimp only [x]
    zify [hge_x, hge_half] at hsplit ⊢
    linarith
  have hodd_y : Odd y := odd_syracuseIter (k - 1) x hodd_x
  have hspec := (syracuseOdd_spec y hodd_y).2
  have hstep_k : syracuseIter k x = syracuseOdd y := by
    conv_lhs => rw [hk1]
    exact BealeMod6nCycleGate.syracuseIter_succ_outer x (k - 1)
  rw [← hstep_k] at hspec
  have hge_y : 1 ≤ 3 ^ (k - 1) * 2 * m := by
    have : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow (k - 1) 3 (by norm_num)
    nlinarith
  have h3y1 : 3 * y + 1 = 2 * 3 ^ k * m - 2 := by
    have hpow3 : 3 * (3 ^ (k - 1) * 2 * m) = 2 * 3 ^ k * m := by
      calc 3 * (3 ^ (k - 1) * 2 * m) = 2 * (3 ^ ((k - 1) + 1) * m) := by rw [pow_succ]; ring
        _ = 2 * 3 ^ k * m := by rw [← hk1]; ring
    have hge_3k : 2 ≤ 2 * 3 ^ k * m := by
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
      nlinarith
    zify [hge_y, hge_3k] at hy_eq hpow3 ⊢
    linarith
  have hm_le_x : m ≤ x := by
    have hpow2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := MultiBlockLinearDrop.two_pow_le_two_pow hk
    have hge_x : 1 ≤ 2 ^ k * m := by nlinarith
    dsimp only [x]
    zify [hge_x]
    nlinarith
  have h2v_pos : 0 < 2 ^ nu2 (3 * y + 1) := by positivity
  have hstrict : 2 ^ nu2 (3 * y + 1) * syracuseIter k x < 2 ^ nu2 (3 * y + 1) * x := by
    have hlt_rhs : 3 * y + 1 < 2 * 3 ^ k * m := by
      have hge_3k : 2 ≤ 2 * 3 ^ k * m := by
        have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
        nlinarith
      zify [hge_3k] at h3y1 ⊢
      linarith
    have hmul_le : 2 * 3 ^ k * m ≤ 2 ^ nu2 (3 * y + 1) * x := by
      calc 2 * 3 ^ k * m ≤ 2 ^ nu2 (3 * y + 1) * m := Nat.mul_le_mul_right m hsink
        _ ≤ 2 ^ nu2 (3 * y + 1) * x := Nat.mul_le_mul_left _ hm_le_x
    linarith
  exact Nat.lt_of_mul_lt_mul_left hstrict

theorem not_ghostSurvives_of_climbing_streak_sink (k m : ℕ) (hk : 1 ≤ k) (hm : Odd m)
    (hsink : 2 * 3 ^ k ≤ 2 ^ nu2 (3 * syracuseIter (k - 1) (2 ^ k * m - 1) + 1)) :
    ¬ oddGhostSurvives (2 ^ k * m - 1) := by
  intro ⟨_, _, hsurv⟩
  exact Nat.lt_irrefl _ (lt_of_lt_of_le (climbing_streak_sink_strict_drop k m hk hm hsink) (hsurv k))

/-- **Burn Out All Positions Law (Pigeonhole Principle on Trajectories)**:
No trajectory can hover inside a finite ceiling `M` without repeating a position
and locking into a closed loop. -/
theorem bounded_orbit_must_cycle (x M : ℕ)
    (hbound : ∀ s : ℕ, syracuseIter s x ≤ M) :
    ∃ i j : ℕ, i < j ∧ syracuseIter i x = syracuseIter j x := by
  by_contra hno
  have hinj : Set.InjOn (fun s => syracuseIter s x) (Finset.range (M + 2)) := by
    intro a _ b _ hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso; exact hno ⟨a, b, hlt, hab⟩
    · rfl
    · exfalso; exact hno ⟨b, a, hgt, hab.symm⟩
  have hsub : (Finset.range (M + 2)).image (fun s => syracuseIter s x) ⊆ Finset.range (M + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound s))
  have hcard_eq : ((Finset.range (M + 2)).image (fun s => syracuseIter s x)).card = M + 2 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard_le : ((Finset.range (M + 2)).image (fun s => syracuseIter s x)).card ≤ M + 1 := by
    calc ((Finset.range (M + 2)).image (fun s => syracuseIter s x)).card
        ≤ (Finset.range (M + 1)).card := Finset.card_le_card hsub
      _ = M + 1 := Finset.card_range (M + 1)
  linarith

/-- **No Hovering Fork**:
Every `oddGhostSurvives x` trajectory must either close a loop or climb past every ceiling `M`. -/
theorem hover_impossible_loop_or_unbounded_rise (x : ℕ) (_hsurv : oddGhostSurvives x) :
    (∃ i j : ℕ, i < j ∧ syracuseIter i x = syracuseIter j x) ∨
    (∀ M : ℕ, ∃ s : ℕ, M < syracuseIter s x) := by
  by_cases hbound : ∀ M : ℕ, ∃ s : ℕ, M < syracuseIter s x
  · exact Or.inr hbound
  · push_neg at hbound
    rcases hbound with ⟨M, hM⟩
    exact Or.inl (bounded_orbit_must_cycle x M hM)

/-- **Unconditional 1-Cycle Exclusion**:
No odd integer `x ≥ 3` can be a fixed point of the accelerated Syracuse map (`syracuseIter 1 x ≠ x`). -/
theorem no_syracuse_one_cycle (x : ℕ) (hx : Odd x) (hx3 : 3 ≤ x) :
    syracuseIter 1 x ≠ x := by
  intro hcyc
  have hspec := (syracuseOdd_spec x hx).2
  have hodd1 : syracuseOdd x = x := hcyc
  rw [hodd1] at hspec
  have hnu : 2 ≤ nu2 (3 * x + 1) := by
    by_contra hlt
    have hle1 : nu2 (3 * x + 1) ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    rcases Nat.eq_zero_or_pos (nu2 (3 * x + 1)) with h0 | hpos
    · rw [h0, pow_zero, one_mul] at hspec; linarith
    · have h1 : nu2 (3 * x + 1) = 1 := by linarith
      rw [h1, pow_one] at hspec; linarith
  have hpow4 : 4 ≤ 2 ^ nu2 (3 * x + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ nu2 (3 * x + 1) := MultiBlockLinearDrop.two_pow_le_two_pow hnu
  nlinarith

/-- **Unconditional 2-Cycle Exclusion**:
No odd integer `x ≥ 3` can return to `x` in 2 accelerated Syracuse steps (`syracuseIter 2 x ≠ x`). -/
theorem no_syracuse_two_cycle (x : ℕ) (hx : Odd x) (hx3 : 3 ≤ x) :
    syracuseIter 2 x ≠ x := by
  intro hcyc
  set y := syracuseOdd x
  have hy_odd : Odd y := (syracuseOdd_spec x hx).1
  have hy_step : syracuseOdd y = x := hcyc
  have hy3 : 3 ≤ y := by
    rcases hy_odd with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · subst hq0
      have hy1 : y = 1 := by linarith
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h4eq : 3 * 1 + 1 = 2 ^ 2 := by norm_num
      have hnu4 : nu2 (3 * 1 + 1) = 2 := by
        unfold nu2
        rw [h4eq, if_neg (by norm_num), padicValNat.prime_pow 2]
      have hsyr1 : syracuseOdd 1 = 1 := by
        unfold syracuseOdd
        rw [hnu4, h4eq]
        norm_num
      rw [hy1, hsyr1] at hy_step
      linarith
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      linarith
  set v1 := nu2 (3 * x + 1)
  set v2 := nu2 (3 * y + 1)
  have heq1 : 2 ^ v1 * y = 3 * x + 1 := (syracuseOdd_spec x hx).2
  have heq2 : 2 ^ v2 * x = 3 * y + 1 := by
    have h := (syracuseOdd_spec y hy_odd).2
    rwa [hy_step] at h
  have hcomb : 2 ^ (v1 + v2) * x = 9 * x + 3 + 2 ^ v1 := by
    calc 2 ^ (v1 + v2) * x
        = 2 ^ v1 * (2 ^ v2 * x) := by rw [pow_add]; ring
      _ = 2 ^ v1 * (3 * y + 1) := by rw [heq2]
      _ = 3 * (2 ^ v1 * y) + 2 ^ v1 := by ring
      _ = 3 * (3 * x + 1) + 2 ^ v1 := by rw [heq1]
      _ = 9 * x + 3 + 2 ^ v1 := by ring
  have hv1_pos : 1 ≤ 2 ^ v1 := Nat.one_le_two_pow
  have hv_gt8 : 2 ^ 3 * x < 2 ^ (v1 + v2) * x := by linarith
  have hv_lt : 2 ^ 3 < 2 ^ (v1 + v2) := Nat.lt_of_mul_lt_mul_right hv_gt8
  have hv_ge4 : 4 ≤ v1 + v2 := by
    by_contra hlt
    have hle3 : v1 + v2 ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hpow_le : 2 ^ (v1 + v2) ≤ 2 ^ 3 := MultiBlockLinearDrop.two_pow_le_two_pow hle3
    linarith
  have hpow16 : 16 ≤ 2 ^ (v1 + v2) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (v1 + v2) := MultiBlockLinearDrop.two_pow_le_two_pow hv_ge4
  have hv1_le_x : 2 ^ v1 ≤ x := by nlinarith
  nlinarith


/-- **General `L`-Step Affine Trajectory Law (`L = 0 → ∞`)**:
For every odd integer `x` and step count `L`,
`2 ^ cumNu2 x L * syracuseIter L x = 3 ^ L * x + BealeMod6nCycleGate.affineCarry x L`. -/
theorem syracuseIter_affine_general (x L : ℕ) (hx : Odd x) :
    2 ^ cumNu2 x L * syracuseIter L x = 3 ^ L * x + BealeMod6nCycleGate.affineCarry x L :=
  BealeMod6nCycleGate.syracuseIter_affine_formula x L hx

/-- **General `L`-Cycle Diophantine Balance (`L = 1 → ∞`)**:
Any odd integer `x ≥ 3` returning to `x` in `L ≥ 1` accelerated steps satisfies
`3 ^ L < 2 ^ cumNu2 x L` and `(2 ^ cumNu2 x L - 3 ^ L) * x = BealeMod6nCycleGate.affineCarry x L`. -/
theorem cycle_affine_balance_general (x L : ℕ) (hx : Odd x) (hx3 : 3 ≤ x) (hL : 1 ≤ L)
    (hcyc : syracuseIter L x = x) :
    3 ^ L < 2 ^ cumNu2 x L ∧
    (2 ^ cumNu2 x L - 3 ^ L) * x = BealeMod6nCycleGate.affineCarry x L := by
  have haff := syracuseIter_affine_general x L hx
  rw [hcyc] at haff
  have hL1 : L = (L - 1) + 1 := (Nat.sub_add_cancel hL).symm
  have hC_pos : 1 ≤ BealeMod6nCycleGate.affineCarry x L := by
    rw [hL1]
    simp only [BealeMod6nCycleGate.affineCarry]
    have hpow : 1 ≤ 2 ^ cumNu2 x (L - 1) := Nat.one_le_two_pow
    linarith
  have hpow_lt : 3 ^ L < 2 ^ cumNu2 x L := by nlinarith
  have hle : 3 ^ L ≤ 2 ^ cumNu2 x L := le_of_lt hpow_lt
  have hbal : (2 ^ cumNu2 x L - 3 ^ L) * x = BealeMod6nCycleGate.affineCarry x L := by
    zify [hle] at haff ⊢
    linarith
  exact ⟨hpow_lt, hbal⟩

/-- **Unconditional 3-Cycle Exclusion**:
No odd integer `x ≥ 3` can return to `x` in 3 accelerated Syracuse steps (`syracuseIter 3 x ≠ x`). -/
theorem no_syracuse_three_cycle (x : ℕ) (hx : Odd x) (hx3 : 3 ≤ x) :
    syracuseIter 3 x ≠ x := by
  intro hcyc
  set y := syracuseOdd x
  set z := syracuseOdd y
  have hy_odd : Odd y := (syracuseOdd_spec x hx).1
  have hz_odd : Odd z := (syracuseOdd_spec y hy_odd).1
  have hz_step : syracuseOdd z = x := hcyc
  set v1 := nu2 (3 * x + 1)
  set v2 := nu2 (3 * y + 1)
  set v3 := nu2 (3 * z + 1)
  have heq1 : 2 ^ v1 * y = 3 * x + 1 := (syracuseOdd_spec x hx).2
  have heq2 : 2 ^ v2 * z = 3 * y + 1 := (syracuseOdd_spec y hy_odd).2
  have heq3 : 2 ^ v3 * x = 3 * z + 1 := by
    have h := (syracuseOdd_spec z hz_odd).2
    rwa [hz_step] at h
  have hv1_pos : 1 ≤ v1 := by
    by_contra hlt
    have hv0 : v1 = 0 := Nat.eq_zero_of_not_pos hlt
    have heq1' := heq1
    rw [hv0, pow_zero, one_mul] at heq1'
    rcases hx with ⟨a, ha⟩
    rcases hy_odd with ⟨b, hb⟩
    rw [ha, hb] at heq1'
    have hmod : (2 * b + 1) % 2 = (6 * a + 4) % 2 := by
      have : 6 * a + 4 = 3 * (2 * a + 1) + 1 := by ring
      rw [this, ← heq1']
    norm_num [Nat.add_mod, Nat.mul_mod] at hmod
  have hv2_pos : 1 ≤ v2 := by
    by_contra hlt
    have hv0 : v2 = 0 := Nat.eq_zero_of_not_pos hlt
    have heq2' := heq2
    rw [hv0, pow_zero, one_mul] at heq2'
    rcases hy_odd with ⟨a, ha⟩
    rcases hz_odd with ⟨b, hb⟩
    rw [ha, hb] at heq2'
    have hmod : (2 * b + 1) % 2 = (6 * a + 4) % 2 := by
      have : 6 * a + 4 = 3 * (2 * a + 1) + 1 := by ring
      rw [this, ← heq2']
    norm_num [Nat.add_mod, Nat.mul_mod] at hmod
  have hv3_pos : 1 ≤ v3 := by
    by_contra hlt
    have hv0 : v3 = 0 := Nat.eq_zero_of_not_pos hlt
    have heq3' := heq3
    rw [hv0, pow_zero, one_mul] at heq3'
    rcases hz_odd with ⟨a, ha⟩
    rcases hx with ⟨b, hb⟩
    rw [ha, hb] at heq3'
    have hmod : (2 * b + 1) % 2 = (6 * a + 4) % 2 := by
      have : 6 * a + 4 = 3 * (2 * a + 1) + 1 := by ring
      rw [this, ← heq3']
    norm_num [Nat.add_mod, Nat.mul_mod] at hmod
  have hcomb0 : 2 ^ (v1 + v2 + v3) * x = 27 * x + 9 + 3 * 2 ^ v1 + 2 ^ (v1 + v2) := by
    calc 2 ^ (v1 + v2 + v3) * x
        = 2 ^ (v1 + v2) * (2 ^ v3 * x) := by rw [pow_add]; ring
      _ = 2 ^ (v1 + v2) * (3 * z + 1) := by rw [heq3]
      _ = 3 * (2 ^ v1 * (2 ^ v2 * z)) + 2 ^ (v1 + v2) := by rw [pow_add]; ring
      _ = 3 * (2 ^ v1 * (3 * y + 1)) + 2 ^ (v1 + v2) := by rw [heq2]
      _ = 9 * (2 ^ v1 * y) + 3 * 2 ^ v1 + 2 ^ (v1 + v2) := by ring
      _ = 9 * (3 * x + 1) + 3 * 2 ^ v1 + 2 ^ (v1 + v2) := by rw [heq1]
      _ = 27 * x + 9 + 3 * 2 ^ v1 + 2 ^ (v1 + v2) := by ring
  have hp1_pos : 1 ≤ 2 ^ v1 := Nat.one_le_two_pow
  have hp12_pos : 1 ≤ 2 ^ (v1 + v2) := Nat.one_le_two_pow
  have hv_gt27 : 27 * x < 2 ^ (v1 + v2 + v3) * x := by linarith
  have hv_ge5 : 5 ≤ v1 + v2 + v3 := by
    by_contra hlt
    have hle4 : v1 + v2 + v3 ≤ 4 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
    have hpow_le : 2 ^ (v1 + v2 + v3) ≤ 16 := MultiBlockLinearDrop.two_pow_le_two_pow hle4
    have h16x : 2 ^ (v1 + v2 + v3) * x ≤ 16 * x := Nat.mul_le_mul_right x hpow_le
    linarith
  have hP32_0 : 32 ≤ 2 ^ (v1 + v2 + v3) := MultiBlockLinearDrop.two_pow_le_two_pow hv_ge5
  have h1_le_12 : 2 ^ v1 ≤ 2 ^ (v1 + v2) :=
    MultiBlockLinearDrop.two_pow_le_two_pow (Nat.le_add_right v1 v2)
  rcases eq_or_lt_of_le hv3_pos with hv3_eq1 | hv3_gt1
  · have hv3_1 : v3 = 1 := hv3_eq1.symm
    have h2x : 2 * x = 3 * z + 1 := by
      have h := heq3
      rw [hv3_1, pow_one] at h
      exact h
    have hP_split : 2 ^ (v1 + v2 + v3) = 2 * 2 ^ (v1 + v2) := by
      rw [hv3_1, pow_succ']; ring
    generalize hP_def : 2 ^ (v1 + v2 + v3) = P at hcomb0 hv_gt27 hP32_0 hP_split
    have hP_le : 4 * (P * x) ≤ 108 * x + 36 + 8 * P := by
      have h1 : 2 * 2 ^ v1 ≤ P := by linarith
      have h2 : 2 * 2 ^ (v1 + v2) = P := by linarith
      linarith
    have hx_le14 : x ≤ 14 := by
      by_contra hgt14
      have hx15 : 15 ≤ x := Nat.lt_of_not_ge hgt14
      have h60 : 60 * P ≤ 4 * (P * x) := by
        calc 60 * P = P * 60 := by ring
          _ ≤ P * (4 * x) := Nat.mul_le_mul_left P (by linarith)
          _ = 4 * (P * x) := by ring
      have h8P : 8 * P ≤ 4 * (P * x) := by linarith
      have hsub1 : P * (4 * x - 8) + 8 * P = 4 * (P * x) := by
        calc P * (4 * x - 8) + 8 * P = P * (4 * x - 8 + 8) := by ring
          _ = P * (4 * x) := by rw [Nat.sub_add_cancel (by linarith)]
          _ = 4 * (P * x) := by ring
      have hsub2 : 32 * (4 * x - 8) + 256 = 128 * x := by
        calc 32 * (4 * x - 8) + 256 = 32 * (4 * x - 8 + 8) := by ring
          _ = 32 * (4 * x) := by rw [Nat.sub_add_cancel (by linarith)]
          _ = 128 * x := by ring
      have hmul_32 : 32 * (4 * x - 8) ≤ P * (4 * x - 8) := Nat.mul_le_mul_right (4 * x - 8) hP32_0
      linarith
    rcases hx with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by linarith
    have hk6 : k ≤ 6 := by linarith
    interval_cases k
    · norm_num at h2x; rcases le_or_gt z 1 with hz1 | hz2 <;> linarith
    · norm_num at h2x
      have hz3 : z = 3 := by linarith
      rw [hz3] at heq2
      rcases hy_odd with ⟨q, hq⟩
      rw [hq] at heq2
      have hmod3 : (2 ^ v2 * 3) % 3 = (6 * q + 4) % 3 := by
        have : 6 * q + 4 = 3 * (2 * q + 1) + 1 := by ring
        rw [this, ← heq2]
      norm_num [Nat.add_mod, Nat.mul_mod] at hmod3
    · norm_num at h2x; rcases le_or_gt z 4 with hz4 | hz5 <;> linarith
    · norm_num at h2x; rcases le_or_gt z 5 with hz5 | hz6 <;> linarith
    · norm_num at h2x
      have hz7 : z = 7 := by linarith
      rw [hz7] at heq2
      have h4_le_1 : 4 * y ≤ 3 * (2 * 5 + 1) + 1 := by linarith
      have hy_le8 : y ≤ 8 := by linarith
      rcases hy_odd with ⟨q, hq⟩
      have hq3 : q ≤ 3 := by linarith
      interval_cases q
      · norm_num [hq] at heq1 heq2
        have hv1_1 : v1 = 1 := by
          by_contra hne
          have hv2 : 2 ≤ v1 := by
            rcases eq_or_lt_of_le hv1_pos with h1 | h2
            · exfalso; exact hne h1.symm
            · exact h2
          have h4 : 4 ≤ 2 ^ v1 := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ v1 := MultiBlockLinearDrop.two_pow_le_two_pow hv2
          linarith
        rw [hv1_1] at heq1; norm_num at heq1
      · norm_num [hq] at heq1
        have hv1_1 : v1 = 1 := by
          by_contra hne
          have hv2 : 2 ≤ v1 := by
            rcases eq_or_lt_of_le hv1_pos with h1 | h2
            · exfalso; exact hne h1.symm
            · exact h2
          have h4 : 4 ≤ 2 ^ v1 := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ v1 := MultiBlockLinearDrop.two_pow_le_two_pow hv2
          linarith
        rw [hv1_1] at heq1; norm_num at heq1
      · norm_num [hq] at heq1
        have hv1_1 : v1 = 1 := by
          by_contra hne
          have hv2 : 2 ≤ v1 := by
            rcases eq_or_lt_of_le hv1_pos with h1 | h2
            · exfalso; exact hne h1.symm
            · exact h2
          have h4 : 4 ≤ 2 ^ v1 := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ v1 := MultiBlockLinearDrop.two_pow_le_two_pow hv2
          linarith
        rw [hv1_1] at heq1; norm_num at heq1
      · norm_num [hq] at heq1
        have hv1_1 : v1 = 1 := by
          by_contra hne
          have hv2 : 2 ≤ v1 := by
            rcases eq_or_lt_of_le hv1_pos with h1 | h2
            · exfalso; exact hne h1.symm
            · exact h2
          have h4 : 4 ≤ 2 ^ v1 := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ v1 := MultiBlockLinearDrop.two_pow_le_two_pow hv2
          linarith
        rw [hv1_1] at heq1; norm_num at heq1
    · norm_num at h2x; rcases le_or_gt z 8 with hz8 | hz9 <;> linarith
  · have hv3_ge2 : 2 ≤ v3 := hv3_gt1
    have hP_ge4_0 : 4 * 2 ^ (v1 + v2) ≤ 2 ^ (v1 + v2 + v3) := by
      calc 4 * 2 ^ (v1 + v2) = 2 ^ (v1 + v2) * 2 ^ 2 := by ring
        _ ≤ 2 ^ (v1 + v2) * 2 ^ v3 := Nat.mul_le_mul_left _ (MultiBlockLinearDrop.two_pow_le_two_pow hv3_ge2)
        _ = 2 ^ (v1 + v2 + v3) := (pow_add 2 (v1 + v2) v3).symm
    generalize hP_def : 2 ^ (v1 + v2 + v3) = P at hcomb0 hv_gt27 hP32_0 hP_ge4_0
    have hPx_le : P * x ≤ 27 * x + 9 + P := by linarith
    have hx_le8 : x ≤ 8 := by
      by_contra hgt8
      have hx9 : 9 ≤ x := Nat.lt_of_not_ge hgt8
      have h32_sub : 32 * (x - 1) ≤ P * (x - 1) := Nat.mul_le_mul_right (x - 1) hP32_0
      have hsub1 : P * (x - 1) + P = P * x := by
        calc P * (x - 1) + P = P * (x - 1 + 1) := by ring
          _ = P * x := by rw [Nat.sub_add_cancel (by linarith)]
      have hsub2 : 32 * (x - 1) + 32 = 32 * x := by
        calc 32 * (x - 1) + 32 = 32 * (x - 1 + 1) := by ring
          _ = 32 * x := by rw [Nat.sub_add_cancel (by linarith)]
      linarith
    rcases hx with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by linarith
    have hk3 : k ≤ 3 := by linarith
    have h2P_le : 2 * P ≤ 2 * k * P := by
      calc 2 * P = P * 2 := by ring
        _ ≤ P * (2 * k) := Nat.mul_le_mul_left P (by linarith)
        _ = 2 * k * P := by ring
    have hPx_exp : P * (2 * k + 1) = 2 * k * P + P := by ring
    have hP_ub : P ≤ 27 * k + 18 := by linarith
    have hP_lt128 : P < 128 := by linarith
    have hv_le6 : v1 + v2 + v3 ≤ 6 := by
      by_contra hgt6
      have hv_ge7 : 7 ≤ v1 + v2 + v3 := Nat.lt_of_not_ge hgt6
      have h128 : 128 ≤ P := by
        rw [← hP_def]
        exact MultiBlockLinearDrop.two_pow_le_two_pow hv_ge7
      linarith
    have hP_eq32 : P = 32 := by
      rcases eq_or_lt_of_le hv_ge5 with hv5 | hv_gt5
      · rw [← hP_def, ← hv5]; norm_num
      · exfalso
        have hv6 : v1 + v2 + v3 = 6 := by linarith
        have hP64 : P = 64 := by rw [← hP_def, hv6]; norm_num
        rw [hP64] at hPx_le
        linarith
    have hv_sum5 : v1 + v2 + v3 = 5 := by
      by_contra hne5
      have hv_ge6 : 6 ≤ v1 + v2 + v3 := by
        rcases eq_or_lt_of_le hv_ge5 with h5 | h6
        · exfalso; exact hne5 h5.symm
        · exact h6
      have h64 : 64 ≤ P := by
        rw [← hP_def]
        exact MultiBlockLinearDrop.two_pow_le_two_pow hv_ge6
      linarith
    have hv12_le3 : v1 + v2 ≤ 3 := by linarith
    have hv1_le2 : v1 ≤ 2 := by linarith
    interval_cases k
    · rw [hP_eq32] at hcomb0; norm_num at hcomb0
      rcases eq_or_lt_of_le hv1_pos with hv1_1 | hv1_2
      · have h1 : v1 = 1 := hv1_1.symm
        rcases eq_or_lt_of_le hv2_pos with hv2_1 | hv2_2
        · have h2 : v2 = 1 := hv2_1.symm
          rw [h1, h2] at hcomb0; norm_num at hcomb0
        · have h2 : v2 = 2 := by linarith
          rw [h1, h2] at hcomb0; norm_num at hcomb0
      · have h1 : v1 = 2 := by linarith
        have h2 : v2 = 1 := by linarith
        rw [h1, h2] at hcomb0; norm_num at hcomb0
    · rw [hP_eq32] at hcomb0; norm_num at hcomb0
      rcases eq_or_lt_of_le hv1_pos with hv1_1 | hv1_2
      · have h1 : v1 = 1 := hv1_1.symm
        rcases eq_or_lt_of_le hv2_pos with hv2_1 | hv2_2
        · have h2 : v2 = 1 := hv2_1.symm
          rw [h1, h2] at hcomb0; norm_num at hcomb0
        · have h2 : v2 = 2 := by linarith
          rw [h1, h2] at hcomb0; norm_num at hcomb0
      · have h1 : v1 = 2 := by linarith
        have h2 : v2 = 1 := by linarith
        rw [h1, h2] at hcomb0; norm_num at hcomb0
    · rw [hP_eq32] at hcomb0; norm_num at hcomb0
      rcases eq_or_lt_of_le hv1_pos with hv1_1 | hv1_2
      · have h1 : v1 = 1 := hv1_1.symm
        rcases eq_or_lt_of_le hv2_pos with hv2_1 | hv2_2
        · have h2 : v2 = 1 := hv2_1.symm
          rw [h1, h2] at hcomb0; norm_num at hcomb0
        · have h2 : v2 = 2 := by linarith
          rw [h1, h2] at hcomb0; norm_num at hcomb0
      · have h1 : v1 = 2 := by linarith
        have h2 : v2 = 1 := by linarith
        rw [h1, h2] at hcomb0; norm_num at hcomb0

end BealeCollatz.TrajectoryClosureLaws
  rcases eq_or_lt_of_le hv3_pos with hv3_eq1 | hv3_gt1
  · have hv3_1 : v3 = 1 := hv3_eq1.symm
    have h2x : 2 * x = 3 * z + 1 := by have h := heq3; rw [hv3_1, pow_one] at h; exact h
    have hP_split : 2 ^ (v1 + v2 + v3) = 2 * 2 ^ (v1 + v2) := by rw [hv3_1, pow_succ']; ring
    generalize hP_def : 2 ^ (v1 + v2 + v3) = P at hcomb0 hv_gt27 hP32_0 hP_split
    have hP_le : 4 * (P * x) ≤ 108 * x + 36 + 8 * P := by
      have h1 : 2 * 2 ^ v1 ≤ P := by linarith
      have h2 : 2 * 2 ^ (v1 + v2) = P := by linarith
      linarith
    have hx_le14 : x ≤ 14 := by
      by_contra hgt14
      have hx15 : 15 ≤ x := Nat.lt_of_not_ge hgt14
      have h60 : 60 * P ≤ 4 * (P * x) := by
        calc 60 * P = P * 60 := by ring
          _ ≤ P * (4 * x) := Nat.mul_le_mul_left P (by linarith)
          _ = 4 * (P * x) := by ring
      have h8P : 8 * P ≤ 4 * (P * x) := by linarith
      have hsub1 : P * (4 * x - 8) + 8 * P = 4 * (P * x) := by
        calc P * (4 * x - 8) + 8 * P = P * (4 * x - 8 + 8) := by ring
          _ = P * (4 * x) := by rw [Nat.sub_add_cancel (by linarith)]
          _ = 4 * (P * x) := by ring
      have hsub2 : 32 * (4 * x - 8) + 256 = 128 * x := by
        calc 32 * (4 * x - 8) + 256 = 32 * (4 * x - 8 + 8) := by ring
          _ = 32 * (4 * x) := by rw [Nat.sub_add_cancel (by linarith)]
          _ = 128 * x := by ring
      have hmul_32 : 32 * (4 * x - 8) ≤ P * (4 * x - 8) := Nat.mul_le_mul_right (4 * x - 8) hP32_0
      linarith
    rcases hx with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by linarith
    have hk6 : k ≤ 6 := by linarith
    interval_cases k
    · norm_num at h2x; rcases le_or_gt z 1 with hz1 | hz2 <;> linarith
    · norm_num at h2x
      have hz3 : z = 3 := by linarith
      rw [hz3] at heq2; rcases hy with ⟨q, hq⟩; rw [hq] at heq2
      have hmod3 : (2 ^ v2 * 3) % 3 = (6 * q + 4) % 3 := by
        have : 6 * q + 4 = 3 * (2 * q + 1) + 1 := by ring
        rw [this, ← heq2]
      norm_num [Nat.add_mod, Nat.mul_mod] at hmod3
    · norm_num at h2x; rcases le_or_gt z 4 with hz4 | hz5 <;> linarith
    · norm_num at h2x; rcases le_or_gt z 5 with hz5 | hz6 <;> linarith
    · norm_num at h2x heq1
      have hz7 : z = 7 := by linarith
      rw [hz7] at heq2
      have hv1_1 : v1 = 1 := by
        by_contra hne
        have hv2 : 2 ≤ v1 := by
          rcases eq_or_lt_of_le hv1_pos with h1 | h2
          · exfalso; exact hne h1.symm
          · exact h2
        have h4 : 4 ≤ 2 ^ v1 := MultiBlockLinearDrop.two_pow_le_two_pow hv2
        rcases hy with ⟨q, rfl⟩
        have : 4 * (2 * q + 1) ≤ 2 ^ v1 * (2 * q + 1) := Nat.mul_le_mul_right _ h4
        rcases le_or_gt q 3 with hq3 | hq4 <;> linarith
      rw [hv1_1, pow_one] at heq1
      have hy17 : y = 17 := by linarith
      rw [hy17] at heq2; norm_num at heq2
      rcases le_or_gt v2 2 with hv2_2 | hv2_3
      · have h4 : 2 ^ v2 ≤ 4 := MultiBlockLinearDrop.two_pow_le_two_pow hv2_2
        have : 2 ^ v2 * 7 ≤ 28 := Nat.mul_le_mul_right 7 h4
        linarith
      · have h8 : 8 ≤ 2 ^ v2 := MultiBlockLinearDrop.two_pow_le_two_pow hv2_3
        have : 56 ≤ 2 ^ v2 * 7 := Nat.mul_le_mul_right 7 h8
        linarith
    · norm_num at h2x; rcases le_or_gt z 8 with hz8 | hz9 <;> linarith
  · have hv3_ge2 : 2 ≤ v3 := hv3_gt1
    have hP_ge4_0 : 4 * 2 ^ (v1 + v2) ≤ 2 ^ (v1 + v2 + v3) := by
      calc 4 * 2 ^ (v1 + v2) = 2 ^ (v1 + v2) * 2 ^ 2 := by ring
        _ ≤ 2 ^ (v1 + v2) * 2 ^ v3 := Nat.mul_le_mul_left _ (MultiBlockLinearDrop.two_pow_le_two_pow hv3_ge2)
        _ = 2 ^ (v1 + v2 + v3) := (pow_add 2 (v1 + v2) v3).symm
    generalize hP_def : 2 ^ (v1 + v2 + v3) = P at hcomb0 hv_gt27 hP32_0 hP_ge4_0
    have hPx_le : P * x ≤ 27 * x + 9 + P := by linarith
    have hx_le8 : x ≤ 8 := by
      by_contra hgt8
      have hx9 : 9 ≤ x := Nat.lt_of_not_ge hgt8
      have h32_sub : 32 * (x - 1) ≤ P * (x - 1) := Nat.mul_le_mul_right (x - 1) hP32_0
      have hsub1 : P * (x - 1) + P = P * x := by
        calc P * (x - 1) + P = P * (x - 1 + 1) := by ring
          _ = P * x := by rw [Nat.sub_add_cancel (by linarith)]
      have hsub2 : 32 * (x - 1) + 32 = 32 * x := by
        calc 32 * (x - 1) + 32 = 32 * (x - 1 + 1) := by ring
          _ = 32 * x := by rw [Nat.sub_add_cancel (by linarith)]
      linarith
    rcases hx with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by linarith
    have hk3 : k ≤ 3 := by linarith
    have h2P_le : 2 * P ≤ 2 * k * P := by
      calc 2 * P = P * 2 := by ring
        _ ≤ P * (2 * k) := Nat.mul_le_mul_left P (by linarith)
        _ = 2 * k * P := by ring
    have hPx_exp : P * (2 * k + 1) = 2 * k * P + P := by ring
    have hP_ub : P ≤ 27 * k + 18 := by linarith
    have hP_lt128 : P < 128 := by linarith
    have hv_le6 : v1 + v2 + v3 ≤ 6 := by
      by_contra hgt6
      have hv_ge7 : 7 ≤ v1 + v2 + v3 := Nat.lt_of_not_ge hgt6
      have h128 : 128 ≤ P := by rw [← hP_def]; exact MultiBlockLinearDrop.two_pow_le_two_pow hv_ge7
      linarith
    have hP_eq32 : P = 32 := by
      rcases eq_or_lt_of_le hv_ge5 with hv5 | hv_gt5
      · rw [← hP_def, ← hv5]; norm_num
      · exfalso
        have hv6 : v1 + v2 + v3 = 6 := by linarith
        have hP64 : P = 64 := by rw [← hP_def, hv6]; norm_num
        rw [hP64] at hPx_le; linarith
    have hv_sum5 : v1 + v2 + v3 = 5 := by
      by_contra hne5
      have hv_ge6 : 6 ≤ v1 + v2 + v3 := by
        rcases eq_or_lt_of_le hv_ge5 with h5 | h6
        · exfalso; exact hne5 h5.symm
        · exact h6
      have h64 : 64 ≤ P := by rw [← hP_def]; exact MultiBlockLinearDrop.two_pow_le_two_pow hv_ge6
      linarith
    have hv12_le3 : v1 + v2 ≤ 3 := by linarith
    have hv1_le2 : v1 ≤ 2 := by linarith
    interval_cases k
    · rw [hP_eq32] at hcomb0; norm_num at hcomb0
      rcases eq_or_lt_of_le hv1_pos with hv1_1 | hv1_2
      · have h1 : v1 = 1 := hv1_1.symm
        rcases eq_or_lt_of_le hv2_pos with hv2_1 | hv2_2
        · have h2 : v2 = 1 := hv2_1.symm; rw [h1, h2] at hcomb0; norm_num at hcomb0
        · have h2 : v2 = 2 := by linarith; rw [h1, h2] at hcomb0; norm_num at hcomb0
      · have h1 : v1 = 2 := by linarith; have h2 : v2 = 1 := by linarith; rw [h1, h2] at hcomb0; norm_num at hcomb0
    · rw [hP_eq32] at hcomb0; norm_num at hcomb0
      rcases eq_or_lt_of_le hv1_pos with hv1_1 | hv1_2
      · have h1 : v1 = 1 := hv1_1.symm
        rcases eq_or_lt_of_le hv2_pos with hv2_1 | hv2_2
        · have h2 : v2 = 1 := hv2_1.symm; rw [h1, h2] at hcomb0; norm_num at hcomb0
        · have h2 : v2 = 2 := by linarith; rw [h1, h2] at hcomb0; norm_num at hcomb0
      · have h1 : v1 = 2 := by linarith; have h2 : v2 = 1 := by linarith; rw [h1, h2] at hcomb0; norm_num at hcomb0
    · rw [hP_eq32] at hcomb0; norm_num at hcomb0
      rcases eq_or_lt_of_le hv1_pos with hv1_1 | hv1_2
      · have h1 : v1 = 1 := hv1_1.symm
        rcases eq_or_lt_of_le hv2_pos with hv2_1 | hv2_2
        · have h2 : v2 = 1 := hv2_1.symm; rw [h1, h2] at hcomb0; norm_num at hcomb0
        · have h2 : v2 = 2 := by linarith; rw [h1, h2] at hcomb0; norm_num at hcomb0
      · have h1 : v1 = 2 := by linarith; have h2 : v2 = 1 := by linarith; rw [h1, h2] at hcomb0; norm_num at hcomb0

/-- **Unconditional 3-Cycle Exclusion**:
No odd integer `x ≥ 3` can return to `x` in 3 accelerated Syracuse steps (`syracuseIter 3 x ≠ x`). -/
theorem no_syracuse_three_cycle (x : ℕ) (hx : Odd x) (hx3 : 3 ≤ x) :
    syracuseIter 3 x ≠ x := by
  intro hcyc
  have hy_odd : Odd (syracuseOdd x) := (syracuseOdd_spec x hx).1
  have hz_odd : Odd (syracuseOdd (syracuseOdd x)) := (syracuseOdd_spec _ hy_odd).1
  have heq3 : 2 ^ nu2 (3 * syracuseOdd (syracuseOdd x) + 1) * x =
      3 * syracuseOdd (syracuseOdd x) + 1 := by
    have h := (syracuseOdd_spec _ hz_odd).2
    have h3 : syracuseOdd (syracuseOdd (syracuseOdd x)) = x := hcyc
    rwa [h3] at h
  exact no_three_cycle_arith x (syracuseOdd x) (syracuseOdd (syracuseOdd x))
    (nu2 (3 * x + 1)) (nu2 (3 * syracuseOdd x + 1)) (nu2 (3 * syracuseOdd (syracuseOdd x) + 1))
    hx hy_odd hz_odd hx3 (syracuseOdd_spec x hx).2 (syracuseOdd_spec _ hy_odd).2 heq3

end BealeCollatz.TrajectoryClosureLaws