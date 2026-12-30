import BealeCollatz.BealeFiniteFuelPincer
import BealeCollatz.ZeroBaseFloorClosure

namespace BealeCollatz.BealeMod6nCycleGate

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring
open BealeCollatz.BealeChainingTheorem BealeCollatz.ZeroBaseFloorClosure

/-- **Universal `Mod-6n` Cycle Gate Theorem (`∀ n ≥ 1`, `0 sorry`)**:
For any odd integer `x ≥ 5` lying on a periodic orbit of length `6 * n` (`n = 1 → ∞`,
`syracuseIter (6 * n) x = x`), `x` must simultaneously satisfy:
1. Post-step-1 `Mod-6` exclusion (`x % 6 = 1 ∨ x % 6 = 5`),
2. Climbing `Mod-12` gate (`x % 4 = 3 → x % 12 = 7 ∨ x % 12 = 11`),
3. Strict exponential valuation bound (`3 ^ (6 * n) < 2 ^ cumNu2 x (6 * n)`), and
4. Exact cycle divisibility (`(2 ^ cumNu2 x (6 * n) - 3 ^ (6 * n)) * x = affineCarry x (6 * n)`). -/
theorem beale_mod6n_cycle_gate {x n : ℕ} (hx : Odd x) (hx5 : 5 ≤ x) (hn : 1 ≤ n)
    (hcyc : syracuseIter (6 * n) x = x) :
    (x % 6 = 1 ∨ x % 6 = 5) ∧
    (x % 4 = 3 → x % 12 = 7 ∨ x % 12 = 11) ∧
    3 ^ (6 * n) < 2 ^ cumNu2 x (6 * n) ∧
    (2 ^ cumNu2 x (6 * n) - 3 ^ (6 * n)) * x = affineCarry x (6 * n) := by
  have hS_pos : 1 ≤ 6 * n := by omega
  have hS_eq : 6 * n = (6 * n - 1) + 1 := by omega
  have h_as_succ : syracuseIter ((6 * n - 1) + 1) x = x := by rwa [← hS_eq]
  have hmod6 : x % 6 = 1 ∨ x % 6 = 5 := by
    rw [← h_as_succ]
    exact syracuseIter_succ_mod_six x (6 * n - 1) hx
  have hmod12 : x % 4 = 3 → x % 12 = 7 ∨ x % 12 = 11 := by
    intro hclimb
    rw [← h_as_succ] at hclimb ⊢
    exact post_step1_climbing_mod_twelve x (6 * n - 1) hx hclimb
  have haff := syracuseIter_affine_formula x (6 * n) hx
  rw [hcyc] at haff
  have hC_pos : 1 ≤ affineCarry x (6 * n) := by
    have h6n_ne : 6 * n ≠ 0 := by omega
    cases h6n : 6 * n with
    | zero => omega
    | succ k =>
      simp only [affineCarry]
      have hpow_pos : 1 ≤ 2 ^ cumNu2 x k := Nat.one_le_two_pow
      omega
  have hpow_lt : 3 ^ (6 * n) < 2 ^ cumNu2 x (6 * n) := by
    nlinarith
  have hdiv_eq : (2 ^ cumNu2 x (6 * n) - 3 ^ (6 * n)) * x = affineCarry x (6 * n) := by
    rw [Nat.sub_mul]
    omega
  exact ⟨hmod6, hmod12, hpow_lt, hdiv_eq⟩

end BealeCollatz.BealeMod6nCycleGate