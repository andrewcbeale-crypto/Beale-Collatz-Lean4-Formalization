import BealeCollatz.ShellDefs
import BealeCollatz.Block19nGeneralization
import BealeCollatz.BealeChainingTheorem

namespace BealeCollatz.EscapeeEradicationLock

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring
open BealeCollatz.ConcreteCRTFilter BealeCollatz.BealeChainingTheorem
open BealeCollatz.ShellDefs BealeCollatz.Block19nGeneralization

theorem potential_escapee_complete_lock {x : ℕ} (hx5 : 5 ≤ x) (hsurv : oddGhostSurvives x) :
    x % 4 = 3 ∧
    (∀ s : ℕ, syracuseIter (s + 1) x % 6 = 1 ∨ syracuseIter (s + 1) x % 6 = 5) ∧
    (∀ s : ℕ, syracuseIter (s + 1) x % 4 = 3 →
      syracuseIter (s + 1) x % 12 = 7 ∨ syracuseIter (s + 1) x % 12 = 11) ∧
    (∀ n : ℕ, 1 ≤ n → 2 * 3 ^ (19 * n) ≤ x → cumNu2 x (19 * n) ≤ 31 * n) := by
  have hx_odd : Odd x := hsurv.2.1
  have hghost : ghostSurvives x := fun ⟨S, hlt⟩ => not_lt_of_ge (hsurv.2.2 S) hlt
  have hmod3 : x % 4 = 3 := by
    have hodd_mod : x % 2 = 1 := Nat.odd_iff.mp hx_odd
    by_cases h1 : x % 4 = 1
    · exfalso
      exact not_ghostSurvives_of_mod4_eq_one x (by linarith) h1 hsurv
    · have hmod24 : (x % 4) % 2 = x % 2 := Nat.mod_mod_of_dvd x (by norm_num)
      have hlt4 : x % 4 < 4 := Nat.mod_lt x (by norm_num)
      interval_cases h : x % 4 <;> simp_all
  refine ⟨hmod3, ?_, ?_, ?_⟩
  · intro s
    exact syracuseIter_succ_mod_six x s hx_odd
  · intro s hclimb
    exact post_step1_climbing_mod_twelve x s hx_odd hclimb
  · intro n hn h_large
    by_contra hgt
    have hge : 31 * n + 1 ≤ cumNu2 x (19 * n) := by
      rcases Nat.lt_or_ge (cumNu2 x (19 * n)) (31 * n + 1) with hlt | hge
      · exfalso; apply hgt; exact Nat.le_of_lt_succ hlt
      · exact hge
    exact not_ghostSurvives_of_19n_valuation_quota hx_odd h_large hn hge hghost

end BealeCollatz.EscapeeEradicationLock