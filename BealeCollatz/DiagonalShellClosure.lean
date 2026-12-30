import BealeCollatz.ConcreteWitnessConstruction

namespace BealeCollatz.DiagonalShellClosure

open BealeCollatz.ConcreteWitnessConstruction

def loneWolfStep (k : ℕ) : ℚ × ℚ :=
  ((1 : ℚ) / 2 ^ k, (1 : ℚ) / 2 ^ (k + 1))

lemma loneWolf_45step_measure_lt_slack (k : ℕ) (hk : 44 ≤ k) :
    (loneWolfStep k).1 + (loneWolfStep k).2 < 132 / 1000 := by
  unfold loneWolfStep
  have h1 : ((2 : ℚ) ^ 44) ≤ (2 : ℚ) ^ k := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
  have h2 : ((2 : ℚ) ^ 45) ≤ (2 : ℚ) ^ (k + 1) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hd1 : (1 : ℚ) / (2 : ℚ) ^ k ≤ 1 / (2 : ℚ) ^ 44 :=
    one_div_le_one_div_of_le (by positivity) h1
  have hd2 : (1 : ℚ) / (2 : ℚ) ^ (k + 1) ≤ 1 / (2 : ℚ) ^ 45 :=
    one_div_le_one_div_of_le (by positivity) h2
  have hnum : (1 : ℚ) / (2 : ℚ) ^ 44 + 1 / (2 : ℚ) ^ 45 < 132 / 1000 := by norm_num
  linarith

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