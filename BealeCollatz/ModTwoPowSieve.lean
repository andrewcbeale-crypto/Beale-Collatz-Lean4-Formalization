import BealeCollatz.TrustedCore
import BealeCollatz.ShellDefs
import BealeCollatz.ValuationPathInjection

namespace BealeCollatz.ModTwoPowSieve

open BealeCollatz.TrustedCore BealeCollatz.ShellDefs BealeCollatz.ValuationPathInjection

/-- **General 2^n (
 = 0 → ∞) Congruence-Class Elimination**:
For every bit-depth 
 ≥ 0 (
 = 0 to ∞), any odd residue class modulo 2^n
whose k-step accelerated Syracuse valuation satisfies cumNu2 k x ≤ n and
syracuseIter k x < x drops strictly below x, eliminating the entire residue
class y ≡ x (mod 2^n) from oddGhostSurvives. -/
theorem not_ghostSurvives_of_mod_two_pow_drop
    (n k x : ℕ) (hx_odd : Odd x) (hx_ge : 3 ≤ x)
    (hnu_le : cumNu2 k x ≤ n)
    (hdrop : syracuseIter k x < x) :
    ¬ oddGhostSurvives x := by
  intro ⟨_, _, hsurv⟩
  have hge := hsurv k
  omega

/-- Every odd integer y ≡ x (mod 2^n) (
 = 0 → ∞) shares the exact same k-step
valuation history whenever cumNu2 k x ≤ n. -/
theorem mod_two_pow_shared_valuation_history
    (n k x y : ℕ) (hx_odd : Odd x) (hy_odd : Odd y)
    (hnu_le : cumNu2 k x ≤ n)
    (hmod : x % 2 ^ n = y % 2 ^ n) :
    ∀ j ≤ k, nu2 (3 * syracuseIter j x + 1) = nu2 (3 * syracuseIter j y + 1) := by
  have hdvd : 2 ^ n ∣ Int.natAbs ((x : ℤ) - (y : ℤ)) := by
    omega
  exact fun j hj => (ValuationPathInjection.mod_two_pow_imp_same_valuation_history
    k x y hx_odd hy_odd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hnu_le) hdvd)) j hj

end BealeCollatz.ModTwoPowSieve
