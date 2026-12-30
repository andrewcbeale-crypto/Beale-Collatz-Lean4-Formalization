import BealeCollatz.Block19nGeneralization
import BealeCollatz.BealeChainingTheorem

namespace BealeCollatz.EscapeeEradicationLock

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring
open BealeCollatz.ConcreteCRTFilter BealeCollatz.BealeChainingTheorem
open BealeCollatz.Block19nGeneralization

/-- **Unified Potential-Escapee Lock (`0 sorry`)**:
Combines the `1 (mod 4)` chain-merge, post-step-1 `mod 6` (`% 3 ≠ 0`) exclusion,
`mod 12` (`7, 11 mod 12`) climbing gate, and universal `19n` (`n = 1 → ∞`) valuation
ceiling into a single theorem constraining every `oddGhostSurvives x` (`x ≥ 5`). -/
theorem potential_escapee_complete_lock {x : ℕ} (hx5 : 5 ≤ x) (hsurv : oddGhostSurvives x) :
    x % 4 = 3 ∧
    (∀ s : ℕ, syracuseIter (s + 1) x % 6 = 1 ∨ syracuseIter (s + 1) x % 6 = 5) ∧
    (∀ s : ℕ, syracuseIter (s + 1) x % 4 = 3 →
      syracuseIter (s + 1) x % 12 = 7 ∨ syracuseIter (s + 1) x % 12 = 11) ∧
    (∀ n : ℕ, 1 ≤ n → cumNu2 x (19 * n) ≤ 31 * n) := by
  have hmod3 : x % 4 = 3 := by
    have hodd_mod : x % 2 = 1 := Nat.odd_iff.mp hsurv.1
    by_cases h1 : x % 4 = 1
    · exfalso
      exact not_ghostSurvives_of_mod_four_eq_one hx5 h1 hsurv.2
    · omega
  refine ⟨hmod3, ?_, ?_, ?_⟩
  · intro s
    exact syracuseIter_succ_mod_six x s hsurv.1
  · intro s hclimb
    exact post_step1_climbing_mod_twelve x s hsurv.1 hclimb
  · intro n hn
    by_contra hgt
    have hge : 31 * n + 1 ≤ cumNu2 x (19 * n) := by omega
    exact not_ghostSurvives_of_19n_valuation_quota hsurv.1 (by omega) hn hge hsurv.2

end BealeCollatz.EscapeeEradicationLock