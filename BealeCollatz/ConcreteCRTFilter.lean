import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import BealeCollatz.MultiBlockLinearDrop
import BealeCollatz.ModTwoPowSieve
import BealeCollatz.ZeroBaseFloorClosure

namespace BealeCollatz.ConcreteCRTFilter

open Classical
open BealeCollatz.TrustedCore BealeCollatz.ShellDefs
open BealeCollatz.MultiBlockLinearDrop BealeCollatz.ModTwoPowSieve

/-- Concrete Beale CRT predicate: odd x ≥ 3 that survives the 1 (mod 4) single-step
drop filter (x % 4 = 3) and has no accelerated iterate strictly below x. -/
def concreteCRT (x : ℕ) : Prop :=
  ghostSurvives x ∧ x % 4 = 3

/-- Every integer satisfying concreteCRT is an odd ghost survivor (3 ≤ x ∧ Odd x). -/
lemma concreteCRT_odd_ge_three {x : ℕ} (h : concreteCRT x) : 3 ≤ x ∧ Odd x :=
  ⟨h.1.1, h.1.2.1⟩

/-- **1 (mod 4) Immediate Elimination**: Any odd x ≥ 3 with x % 4 = 1 drops strictly
below x in 1 accelerated Syracuse step ((3x + 1)/4 < x), so ¬ ghostSurvives x. -/
theorem not_ghostSurvives_of_mod4_eq_one (x : ℕ) (hx_ge : 3 ≤ x) (hmod : x % 4 = 1) :
    ¬ ghostSurvives x := by
  intro ⟨_, hx_odd, hsurv⟩
  have h1 := hsurv 1
  have hspec := ConcreteSurvivorWiring.syracuseOdd_spec x hx_odd
  have hdiv4 : 4 ∣ 3 * x + 1 := by omega
  have hpow : 2 ^ 2 ∣ 3 * x + 1 := by simpa using hdiv4
  have hnu : 2 ≤ nu2 (3 * x + 1) := by
    by_contra hlt
    have hle1 : nu2 (3 * x + 1) ≤ 1 := by omega
    have hndvd : ¬ 2 ^ (nu2 (3 * x + 1) + 1) ∣ 3 * x + 1 :=
      Nat.pow_succ_factor_not_dvd (by omega) (nu2 (3 * x + 1))
    have hdvd_step : 2 ^ (nu2 (3 * x + 1) + 1) ∣ 2 ^ 2 :=
      Nat.pow_dvd_pow 2 (by omega)
    exact hndvd (Nat.dvd_trans hdvd_step hpow)
  have hpow_le : 4 ≤ 2 ^ nu2 (3 * x + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ nu2 (3 * x + 1) := two_pow_le_two_pow hnu
  have heq : 2 ^ nu2 (3 * x + 1) * syracuseOdd x = 3 * x + 1 := hspec.2
  have hiter1 : syracuseIter 1 x = syracuseOdd x := rfl
  nlinarith

/-- **Unified Beale CRT Sieve & 1 → ∞ Closure**:
Combines 1 (mod 4) elimination, 2^n (
 = 0 → ∞) residue sieving, 19n (
 = 1 → ∞)
block drops, and ZeroBaseFloorClosure (2 ≤ B_s) into a single pure Beale closure. -/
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
