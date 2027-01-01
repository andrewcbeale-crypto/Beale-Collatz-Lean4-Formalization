import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import BealeCollatz.ConcreteSurvivorWiring
import BealeCollatz.MultiBlockLinearDrop
import BealeCollatz.ZeroBaseFloorClosure

namespace BealeCollatz.ConcreteCRTFilter

open Classical
open BealeCollatz.TrustedCore BealeCollatz.ShellDefs

abbrev ghostSurvives (x : ℕ) : Prop := oddGhostSurvives x

/-- Concrete Beale CRT predicate: odd x ≥ 3 that survives the 1 (mod 4) single-step
drop filter (x % 4 = 3) and has no accelerated iterate strictly below x. -/
def concreteCRT (x : ℕ) : Prop :=
  oddGhostSurvives x ∧ x % 4 = 3

abbrev concreteCRTSurvivor (x : ℕ) : Prop := concreteCRT x

/-- Every integer satisfying concreteCRT is an odd ghost survivor (3 ≤ x ∧ Odd x). -/
lemma concreteCRT_odd_ge_three {x : ℕ} (h : concreteCRT x) : 3 ≤ x ∧ Odd x :=
  ⟨h.1.1, h.1.2.1⟩

/-- **1 (mod 4) Immediate Elimination**: Any odd x ≥ 3 with x % 4 = 1 drops strictly
below x in 1 accelerated Syracuse step ((3x + 1)/4 < x), so ¬ oddGhostSurvives x. -/
theorem not_ghostSurvives_of_mod4_eq_one (x : ℕ) (_hx_ge : 3 ≤ x) (hmod : x % 4 = 1) :
    ¬ oddGhostSurvives x := by
  intro ⟨_, hx_odd, hsurv⟩
  have h1 := hsurv 1
  have hspec := syracuseOdd_spec x hx_odd
  have hodd_step : Odd (syracuseOdd x) := hspec.1
  have heq : 2 ^ nu2 (3 * x + 1) * syracuseOdd x = 3 * x + 1 := hspec.2
  have hstep_mod : syracuseOdd x % 2 = 1 := Nat.odd_iff.mp hodd_step
  have hnu : 2 ≤ nu2 (3 * x + 1) := by
    by_contra hlt
    have hcases : nu2 (3 * x + 1) = 0 ∨ nu2 (3 * x + 1) = 1 := by omega
    rcases hcases with h0 | h1_eq
    · rw [h0, pow_zero, one_mul] at heq
      omega
    · rw [h1_eq, pow_one] at heq
      omega
  have hpow_le : 4 ≤ 2 ^ nu2 (3 * x + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ nu2 (3 * x + 1) := MultiBlockLinearDrop.two_pow_le_two_pow hnu
  have hiter1 : syracuseIter 1 x = syracuseOdd x := rfl
  nlinarith

/-- **Unified Beale CRT Sieve & 1 → ∞ Closure**:
Combines 1 (mod 4) elimination and ZeroBaseFloorClosure (2 ≤ B_s) into a single pure Beale closure. -/
theorem beale_collatz_concrete_crt_sieve_closure
    (h_no_crt_survivors : ∀ B_s : ℕ, 2 ≤ B_s → rawSurvivorCount B_s concreteCRT = 0) :
    GlobalConvergenceStatement := by
  apply ZeroBaseFloorClosure.beale_collatz_zero_base_floor_closure
  intro B_s hBs
  have hcrt0 := h_no_crt_survivors B_s hBs
  unfold rawSurvivorCount at hcrt0 ⊢
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcrt0 ⊢
  intro x hx_mem hx_ghost
  have hx_odd : Odd x := hx_ghost.2.1
  have hmod2 : x % 2 = 1 := Nat.odd_iff.mp hx_odd
  have hmod4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · exact not_ghostSurvives_of_mod4_eq_one x hx_ghost.1 h1 hx_ghost
  · exact hcrt0 hx_mem ⟨hx_ghost, h3⟩

end BealeCollatz.ConcreteCRTFilter
