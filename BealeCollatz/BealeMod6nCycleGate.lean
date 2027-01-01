import BealeCollatz.BealeFiniteFuelPincer
import BealeCollatz.ZeroBaseFloorClosure

namespace BealeCollatz.BealeMod6nCycleGate

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring
open BealeCollatz.BealeChainingTheorem BealeCollatz.ZeroBaseFloorClosure

def affineCarry (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | S + 1 => 3 * affineCarry x S + 2 ^ cumNu2 x S

lemma syracuseIter_succ_outer (x S : ℕ) :
    syracuseIter (S + 1) x = syracuseOdd (syracuseIter S x) := by
  induction S generalizing x with
  | zero => rfl
  | succ S ih =>
    rw [ValuationPathInjection.syracuseIter_shift, ih, ← ValuationPathInjection.syracuseIter_shift]

lemma syracuseIter_affine_formula (x : ℕ) (S : ℕ) (hx : Odd x) :
    2 ^ cumNu2 x S * syracuseIter S x = 3 ^ S * x + affineCarry x S := by
  induction S with
  | zero => simp [cumNu2, syracuseIter, affineCarry]
  | succ S ih =>
    have hodd_S : Odd (syracuseIter S x) := odd_syracuseIter S x hx
    have hspec := (syracuseOdd_spec (syracuseIter S x) hodd_S).2
    rw [syracuseIter_succ_outer]
    simp only [cumNu2, affineCarry, pow_add, pow_succ]
    calc
      2 ^ cumNu2 x S * 2 ^ nu2 (3 * syracuseIter S x + 1) * syracuseOdd (syracuseIter S x)
          = 2 ^ cumNu2 x S * (2 ^ nu2 (3 * syracuseIter S x + 1) * syracuseOdd (syracuseIter S x)) := by ring
      _ = 2 ^ cumNu2 x S * (3 * syracuseIter S x + 1) := by rw [hspec]
      _ = 3 * (2 ^ cumNu2 x S * syracuseIter S x) + 2 ^ cumNu2 x S := by ring
      _ = 3 * (3 ^ S * x + affineCarry x S) + 2 ^ cumNu2 x S := by rw [ih]
      _ = 3 ^ S * 3 * x + (3 * affineCarry x S + 2 ^ cumNu2 x S) := by ring

theorem beale_mod6n_cycle_gate {x n : ℕ} (hx : Odd x) (_hx5 : 5 ≤ x) (hn : 1 ≤ n)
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
