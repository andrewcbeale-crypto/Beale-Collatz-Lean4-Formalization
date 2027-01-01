import BealeCollatz.TrustedCore
import Mathlib.Data.Finset.Basic

namespace BealeCollatz.ShellDefs

open BealeCollatz.TrustedCore

/-- Dyadic shell [2^(B_s - 1), 2^B_s) of binary bit-length B_s. -/
def dyadicShell (B_s : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (B_s - 1)) (2 ^ B_s)

/-- An odd integer x ≥ 3 whose accelerated Syracuse orbit never drops below x. -/
def oddGhostSurvives (x : ℕ) : Prop :=
  3 ≤ x ∧ Odd x ∧ ∀ s : ℕ, x ≤ syracuseIter s x

/-- An even integer x ≥ 2 whose standard Collatz orbit never drops below x. -/
def evenGhostSurvives (x : ℕ) : Prop :=
  2 ≤ x ∧ Even x ∧ ∀ k : ℕ, x ≤ collatzIter k x

/-- Exact count of elements in dyadicShell B_s satisfying predicate P. -/
def rawSurvivorCount (B_s : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((dyadicShell B_s).filter P).card

/-- Single-step unfolding of TrustedCore.collatzIter. -/
lemma trusted_collatzIter_succ (k x : ℕ) :
    collatzIter (k + 1) x = collatzIter k (collatz x) := rfl

/-- Composition of TrustedCore.collatzIter across k + j steps. -/
lemma trusted_collatzIter_add (k j x : ℕ) :
    collatzIter (k + j) x = collatzIter k (collatzIter j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, trusted_collatzIter_succ, trusted_collatzIter_succ, ih]

end BealeCollatz.ShellDefs
