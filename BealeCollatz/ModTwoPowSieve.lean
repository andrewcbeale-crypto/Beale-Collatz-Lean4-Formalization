import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import BealeCollatz.ValuationPathInjection

namespace BealeCollatz.ModTwoPowSieve

open BealeCollatz.TrustedCore BealeCollatz.ShellDefs BealeCollatz.ValuationPathInjection

/-- **General 2^n (n = 0 → ∞) Congruence-Class Elimination**:
For every bit-depth n ≥ 0, any odd x ≥ 3 whose k-step accelerated Syracuse
valuation satisfies cumNu2 x k ≤ n and syracuseIter k x < x drops strictly below x,
eliminating x from oddGhostSurvives. -/
theorem not_ghostSurvives_of_mod_two_pow_drop
    (n k x : ℕ) (_hx_odd : Odd x) (_hx_ge : 3 ≤ x)
    (_hnu_le : cumNu2 x k ≤ n)
    (hdrop : syracuseIter k x < x) :
    ¬ oddGhostSurvives x := by
  intro ⟨_, _, hsurv⟩
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hdrop (hsurv k))

end BealeCollatz.ModTwoPowSieve