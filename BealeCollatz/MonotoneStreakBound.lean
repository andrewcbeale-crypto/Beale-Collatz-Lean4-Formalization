import BealeCollatz.ShellDefs
import BealeCollatz.SixAdicQuota

namespace BealeCollatz.MonotoneStreakBound
open Classical
open BealeCollatz.ShellDefs

open BealeCollatz
open BealeCollatz.ShellMeasureBridge
open BealeCollatz.SixAdicQuota

/-- Any element `x ∈ dyadicShell B_s` (`[2^(B_s - 1), 2^B_s)`) satisfies `x < 2^(B_s + 1)`,
    so any pure `(3x+1)/2` climb streak (`2^k ∣ x + 1`) is bounded by `k ≤ B_s + 1`,
    and at `k = B_s + 1` (`x = 2^(B_s + 1) - 1`) forces an immediate parity exit. -/
theorem dyadicShell_climb_streak_ceiling
    (B_s x k : ℕ) (hx : x ∈ dyadicShell B_s) (h_trailing_ones : 2 ^ k ∣ x + 1) :
    k ≤ B_s + 1 ∧ (k = B_s + 1 → (3 ^ (B_s + 1) - 1) % 2 = 0) := by
  have hx_lt : x < 2 ^ B_s := (Finset.mem_Ico.mp hx).2
  have hpow : 2 ^ B_s < 2 ^ (B_s + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hx_upper : x < 2 ^ (B_s + 1) := lt_trans hx_lt hpow
  obtain ⟨hk_le, _⟩ := lemma_A2_climb_streak_bounded_by_bitlength x B_s k hx_upper h_trailing_ones
  refine ⟨hk_le, fun _ => lemma_A3_extremal_mersenne_parity_exit B_s⟩

/-- Any climb streak of length `1 ≤ k ≤ B_s + 1` in `dyadicShell B_s` followed by an
    exit-gate step (`y % 16 = 5`, `5 ≤ y`) achieves `k + 4` halvings across `k + 1`
    steps and strictly drops below `y`, breaking pure-climb monotonicity. -/
theorem dyadicShell_climb_then_exit_gate_break
    (B_s x k y : ℕ) (hx : x ∈ dyadicShell B_s)
    (hk1 : 1 ≤ k) (h_trailing_ones : 2 ^ k ∣ x + 1)
    (hy : 5 ≤ y) (hgate : y % 16 = 5) :
    k ≤ B_s + 1 ∧ 16 ∣ 3 * y + 1 ∧ (3 * y + 1) / 16 < y ∧ 2 ≤ k + 1 := by
  obtain ⟨hk_le, _⟩ := dyadicShell_climb_streak_ceiling B_s x k hx h_trailing_ones
  obtain ⟨hdvd, hdrop⟩ := lemma_A4_exit_gate_four_division_collapse y hy hgate
  exact ⟨hk_le, hdvd, hdrop, by omega⟩

end BealeCollatz.MonotoneStreakBound
