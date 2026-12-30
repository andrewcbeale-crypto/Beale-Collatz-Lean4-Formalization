import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
namespace BealeCollatz.LoneWolfMeasureBound
def loneWolfStep : ℕ → ℚ × ℚ
  | 0 => (1 / 2, 1 / 2)
  | k + 1 =>
      let p := loneWolfStep k
      (3 / 4 * p.1 + 1 / 4 * p.2, 1 / 4 * p.1 + 1 / 2 * p.2)
def loneWolfPotential (p : ℚ × ℚ) : ℚ := p.1 + 3 / 4 * p.2
lemma loneWolfStep_nonneg (k : ℕ) : 0 ≤ (loneWolfStep k).1 ∧ 0 ≤ (loneWolfStep k).2 := by
  induction k with
  | zero => simp [loneWolfStep]; norm_num
  | succ k ih => rcases ih with ⟨h1, h2⟩; simp only [loneWolfStep]; constructor <;> linarith
lemma loneWolfPotential_contraction (k : ℕ) :
    loneWolfPotential (loneWolfStep (k + 1)) ≤ (15 / 16) * loneWolfPotential (loneWolfStep k) := by
  have h2 : 0 ≤ (loneWolfStep k).2 := (loneWolfStep_nonneg k).2
  simp only [loneWolfStep, loneWolfPotential]
  linarith
theorem loneWolfPotential_decay (k : ℕ) :
    loneWolfPotential (loneWolfStep k) ≤ (7 / 8) * (15 / 16) ^ k := by
  induction k with
  | zero => simp [loneWolfStep, loneWolfPotential]; norm_num
  | succ k ih =>
      calc loneWolfPotential (loneWolfStep (k + 1))
          ≤ (15 / 16) * loneWolfPotential (loneWolfStep k) := loneWolfPotential_contraction k
        _ ≤ (15 / 16) * ((7 / 8) * (15 / 16) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (7 / 8) * (15 / 16) ^ (k + 1) := by rw [pow_succ]; ring
theorem loneWolf_total_measure_le (k : ℕ) :
    (loneWolfStep k).1 + (loneWolfStep k).2 ≤ (7 / 6) * (15 / 16) ^ k := by
  have h2 : 0 ≤ (loneWolfStep k).2 := (loneWolfStep_nonneg k).2
  have hp := loneWolfPotential_decay k
  unfold loneWolfPotential at hp
  linarith
theorem loneWolf_45step_measure_lt_slack (k : ℕ) (hk : 44 ≤ k) :
    (loneWolfStep k).1 + (loneWolfStep k).2 < 132 / 1000 := by
  have hpow : (15 / 16 : ℚ) ^ k ≤ (15 / 16 : ℚ) ^ 44 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hm := loneWolf_total_measure_le k
  have hnum : (7 / 6 : ℚ) * (15 / 16 : ℚ) ^ 44 < 132 / 1000 := by norm_num
  linarith
end BealeCollatz.LoneWolfMeasureBound
