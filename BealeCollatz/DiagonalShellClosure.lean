import BealeCollatz.ConcreteWitnessConstruction
import BealeCollatz.LoneWolfMeasureBound
namespace BealeCollatz.DiagonalShellClosure
open BealeCollatz.ConcreteWitnessConstruction BealeCollatz.LoneWolfMeasureBound
theorem diagonal_twin_plus_lone_wolf_lt_840 (r k : ℕ) (hk : 44 ≤ k) :
    |Real.cos (Real.pi * (((3 ^ r : ℕ) : ℝ) / 4))| + (((loneWolfStep k).1 + (loneWolfStep k).2 : ℚ) : ℝ) < ((840 / 1000 : ℚ) : ℝ) := by
  have htwin := paired_swap_real_cos_lt_rat_708 r
  have hlw : (((loneWolfStep k).1 + (loneWolfStep k).2 : ℚ) : ℝ) < ((132 / 1000 : ℚ) : ℝ) := by exact_mod_cast loneWolf_45step_measure_lt_slack k hk
  have hsum : ((708 / 1000 : ℚ) : ℝ) + ((132 / 1000 : ℚ) : ℝ) = ((840 / 1000 : ℚ) : ℝ) := by push_cast; norm_num
  linarith
theorem diagonal_shell_bound_of_partition (E_diag : ℚ) (r k : ℕ) (hk : 44 ≤ k)
    (h_decomp : (|E_diag| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ r : ℕ) : ℝ) / 4))| + (((loneWolfStep k).1 + (loneWolfStep k).2 : ℚ) : ℝ)) :
    |E_diag| ≤ 840 / 1000 := by
  have hlt : (|E_diag| : ℝ) < ((840 / 1000 : ℚ) : ℝ) := lt_of_le_of_lt h_decomp (diagonal_twin_plus_lone_wolf_lt_840 r k hk)
  have hq : |E_diag| < 840 / 1000 := by exact_mod_cast hlt
  exact le_of_lt hq
end BealeCollatz.DiagonalShellClosure
