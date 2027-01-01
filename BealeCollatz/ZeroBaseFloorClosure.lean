import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import BealeCollatz.ConcreteSurvivorWiring

namespace BealeCollatz.ZeroBaseFloorClosure

open Classical
open BealeCollatz.TrustedCore BealeCollatz.ShellDefs BealeCollatz.ConcreteSurvivorWiring

/-- **Base Case (
 = 1)**: collatzIter 0 1 = 1. -/
lemma converges_one : ∃ k : ℕ, collatzIter k 1 = 1 :=
  ⟨0, rfl⟩

/-- **Even Step Reduction (
 ≥ 2, even)**: 
 drops to 
 / 2 < n in one step. -/
lemma even_drops_below (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    ∃ m : ℕ, m < n ∧ 1 ≤ m ∧ ∃ j : ℕ, collatzIter j n = m := by
  refine ⟨n / 2, by omega, by omega, 1, ?_⟩
  simp [collatzIter, collatz, heven]

/-- **Odd Non-Ghost Descent (
 ≥ 3, odd, ¬ oddGhostSurvives n)**:
If 
 ≥ 3 is odd and not a ghost number, some Syracuse iterate syracuseIter s n < n,
which lifts directly to a collatzIter step into [1, n). -/
lemma odd_non_ghost_drops_below (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n)
    (hng : ¬ oddGhostSurvives n) :
    ∃ m : ℕ, m < n ∧ 1 ≤ m ∧ ∃ j : ℕ, collatzIter j n = m := by
  have hex : ∃ s : ℕ, syracuseIter s n < n := by
    by_contra hall
    push_neg at hall
    exact hng ⟨hn, hodd, hall⟩
  obtain ⟨s, hs⟩ := hex
  obtain ⟨j, hj⟩ := syracuseIter_eq_collatzIter_of_odd s n hodd
  have hpos : 1 ≤ syracuseIter s n := (Odd.pos (odd_syracuseIter s n hodd))
  exact ⟨syracuseIter s n, hs, hpos, j, hj.symm⟩

/-- **Every 
 ≥ 2 belongs to dyadicShell (Nat.log2 n + 1) with 2 ≤ B_s (1 → ∞)**. -/
lemma mem_dyadicShell_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    2 ≤ Nat.log2 n + 1 ∧ n ∈ dyadicShell (Nat.log2 n + 1) := by
  have hn_ne : n ≠ 0 := by omega
  have hlog : 1 ≤ Nat.log2 n := by
    rw [Nat.le_log2 hn_ne]
    exact hn
  refine ⟨by omega, ?_⟩
  unfold dyadicShell
  rw [Finset.mem_Ico]
  simp only [Nat.add_sub_cancel]
  exact ⟨Nat.log2_self_le hn_ne, Nat.lt_log2_self⟩

/-- **If awSurvivorCount B_s oddGhostSurvives = 0 and 
 ∈ dyadicShell B_s, then ¬ oddGhostSurvives n**. -/
lemma not_oddGhostSurvives_of_rawSurvivorCount_eq_zero
    (B_s n : ℕ) (hmem : n ∈ dyadicShell B_s)
    (hzero : rawSurvivorCount B_s oddGhostSurvives = 0) :
    ¬ oddGhostSurvives n := by
  intro hsurv
  unfold rawSurvivorCount at hzero
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
  exact hzero hmem hsurv

/-- **Main Pure Beale 1 → ∞ (2 ≤ B_s) Closure Theorem**:
Unconditionally reduces GlobalConvergenceStatement (∀ n ≥ 1, ∃ k, collatzIter k n = 1)
across all integers 1 to ∞ (with zero finite base floor and zero Fejér/spectral weights)
to the pure combinatorial condition ∀ B_s ≥ 2, rawSurvivorCount B_s oddGhostSurvives = 0. -/
theorem beale_collatz_zero_base_floor_closure
    (h_no_ghosts : ∀ B_s : ℕ, 2 ≤ B_s → rawSurvivorCount B_s oddGhostSurvives = 0) :
    GlobalConvergenceStatement := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; exact converges_one
    · have hn2 : 2 ≤ n := by omega
      by_cases heven : n % 2 = 0
      · obtain ⟨m, hmlt, hmpos, j, hj⟩ := even_drops_below n hn2 heven
        obtain ⟨k, hk⟩ := ih m hmlt hmpos
        exact ⟨k + j, by rw [trusted_collatzIter_add, hj, hk]⟩
      · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
        obtain ⟨hBs, hmem⟩ := mem_dyadicShell_of_two_le n hn2
        have hng : ¬ oddGhostSurvives n :=
          not_oddGhostSurvives_of_rawSurvivorCount_eq_zero _ n hmem (h_no_ghosts _ hBs)
        obtain ⟨m, hmlt, hmpos, j, hj⟩ :=
          odd_non_ghost_drops_below n (by omega) hodd hng
        obtain ⟨k, hk⟩ := ih m hmlt hmpos
        exact ⟨k + j, by rw [trusted_collatzIter_add, hj, hk]⟩

end BealeCollatz.ZeroBaseFloorClosure
