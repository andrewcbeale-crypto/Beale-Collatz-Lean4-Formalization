import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt

namespace BealeCollatz

theorem midpoint_fejer_pointwise {s M : ℝ} (hM : 0 < M) (hs : |s| ≤ M / 2) :
    1 ≤ 2 * (1 - |s| / M) := by
  have hdiv : |s| / M ≤ 1 / 2 := by
    rw [div_le_iff₀ hM]
    linarith
  linarith

theorem fejer_mid_j3_exact :
    2 / (16 * (Real.sin (Real.pi / 8)) ^ 2) = (2 + Real.sqrt 2) / 4 := by
  have hsin_sq : (Real.sin (Real.pi / 8)) ^ 2 = (2 - Real.sqrt 2) / 4 := by
    have h := Real.sin_sq_pi_div_eight
    rw [h]
    have hnonneg : 0 ≤ 2 - Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      (Real.sqrt (2 - Real.sqrt 2) / 2) ^ 2
          = (Real.sqrt (2 - Real.sqrt 2)) ^ 2 / 4 := by ring
      _ = (2 - Real.sqrt 2) / 4 := by rw [Real.sq_sqrt hnonneg]
  rw [hsin_sq]
  have hdenom : 2 - Real.sqrt 2 ≠ 0 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  field_simp [hdenom]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem fejer_mid_j3_rational_bound :
    2 / (16 * (Real.sin (Real.pi / 8)) ^ 2) < (1067 : ℝ) / 1250 := by
  rw [fejer_mid_j3_exact]
  have hsqrt : Real.sqrt 2 < (141422 : ℝ) / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end BealeCollatz
