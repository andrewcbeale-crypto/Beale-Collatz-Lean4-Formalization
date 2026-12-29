import BealeCollatz.Block19ScalingBridge

namespace BealeCollatz.ZeroCliffModulusCollapse

open BealeCollatz

theorem theorem_92_crt_modulus_surplus_over_height_gain
    (k L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    2 ^ (45 * k + 80) < 2 ^ (20 * k + 31 * L + 19) * 3 ^ (16 * k + 19 * L) := by
  have hk25 : (2 ^ 25) ^ k < (3 ^ 16) ^ k :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hL30 : (2 ^ 30) ^ L < (3 ^ 19) ^ L :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h25 : 2 ^ (25 * k) < 3 ^ (16 * k) := by
    simpa [← pow_mul] using hk25
  have h30 : 2 ^ (30 * L) < 3 ^ (19 * L) := by
    simpa [← pow_mul] using hL30
  have h61 : (2 : ℕ) ^ 61 ≤ 2 ^ (61 * L) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h_prod : 2 ^ (25 * k + 30 * L + 61) < 3 ^ (16 * k + 19 * L) := by
    rw [pow_add, pow_add, pow_add]
    calc
      2 ^ (25 * k) * 2 ^ (30 * L) * 2 ^ 61
          ≤ 2 ^ (25 * k) * 2 ^ (30 * L) * 2 ^ (61 * L) :=
            Nat.mul_le_mul_left _ h61
      _ < 3 ^ (16 * k) * 3 ^ (19 * L) * 1 := by
            have h1 : 2 ^ (25 * k) * 2 ^ (30 * L) < 3 ^ (16 * k) * 3 ^ (19 * L) :=
              Nat.mul_lt_mul_of_lt_of_lt h25 h30
            omega
      _ = 3 ^ (16 * k + 19 * L) := by rw [mul_one, ← pow_add]
  have h_exp_le : 45 * k + 80 ≤ (20 * k + 31 * L + 19) + (25 * k + 30 * L + 61) := by omega
  calc
    2 ^ (45 * k + 80)
        ≤ 2 ^ ((20 * k + 31 * L + 19) + (25 * k + 30 * L + 61)) :=
          Nat.pow_le_pow_right (by omega) h_exp_le
    _ = 2 ^ (20 * k + 31 * L + 19) * 2 ^ (25 * k + 30 * L + 61) := pow_add _ _ _
    _ < 2 ^ (20 * k + 31 * L + 19) * 3 ^ (16 * k + 19 * L) :=
          Nat.mul_lt_mul_of_pos_left h_prod (by positivity)

theorem theorem_101a_relative_wiggle_room_collapse
    (n₀ m M_m r_m : ℕ)
    (h_mod_growth : 2 ^ (57 + 125 * m) ≤ M_m)
    (h_cycles_bound : n₀ ≤ m)
    (h_cong : n₀ % M_m = r_m) :
    n₀ < M_m ∧ n₀ / M_m = 0 ∧ n₀ = r_m := by
  have h_gt : n₀ < M_m := by
    calc n₀ ≤ m := h_cycles_bound
      _ < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 2 ^ (57 + 125 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ M_m := h_mod_growth
  refine ⟨h_gt, Nat.div_eq_of_lt h_gt, ?_⟩
  rw [← Nat.mod_eq_of_lt h_gt, h_cong]

theorem theorem_101b_cycle_modulus_step_multiplier
    (M_prev k L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    2 ^ 125 * M_prev ≤
      (2 ^ (20 * k + 31 * L + 19) * 3 ^ (16 * k + 19 * L)) * M_prev := by
  have h_surplus := theorem_92_crt_modulus_surplus_over_height_gain k L hk hL
  have h125 : 2 ^ 125 ≤ 2 ^ (45 * k + 80) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h_step : 2 ^ 125 ≤ 2 ^ (20 * k + 31 * L + 19) * 3 ^ (16 * k + 19 * L) :=
    le_trans h125 (le_of_lt h_surplus)
  exact Nat.mul_le_mul_right M_prev h_step

def cumLockModulus (cycleParams : ℕ → ℕ × ℕ) : ℕ → ℕ
  | 0 => 2 ^ 57
  | m + 1 =>
    let (k, L) := cycleParams m
    (2 ^ (20 * k + 31 * L + 19) * 3 ^ (16 * k + 19 * L)) * cumLockModulus cycleParams m

theorem theorem_110a_inductive_wiggle_room_pullback
    (n₀ : ℕ) (cycleParams : ℕ → ℕ × ℕ)
    (h_valid : ∀ i : ℕ, 1 ≤ (cycleParams i).1 ∧ 1 ≤ (cycleParams i).2) :
    (∀ m : ℕ, 2 ^ (57 + 125 * m) ≤ cumLockModulus cycleParams m) ∧
    (n₀ < cumLockModulus cycleParams n₀ ∧
     n₀ / cumLockModulus cycleParams n₀ = 0 ∧
     n₀ = n₀ % cumLockModulus cycleParams n₀) := by
  have h_growth : ∀ m : ℕ, 2 ^ (57 + 125 * m) ≤ cumLockModulus cycleParams m := by
    intro m
    induction m with
    | zero => simp [cumLockModulus]
    | succ m ih =>
      obtain ⟨hk, hL⟩ := h_valid m
      have h_step := theorem_101b_cycle_modulus_step_multiplier
        (cumLockModulus cycleParams m) (cycleParams m).1 (cycleParams m).2 hk hL
      have h_mul : 2 ^ 125 * 2 ^ (57 + 125 * m) ≤
          2 ^ 125 * cumLockModulus cycleParams m :=
        Nat.mul_le_mul_left (2 ^ 125) ih
      have h_exp : 2 ^ (57 + 125 * (m + 1)) = 2 ^ 125 * 2 ^ (57 + 125 * m) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [cumLockModulus]
      rw [h_exp]
      exact le_trans h_mul h_step
  refine ⟨h_growth, ?_⟩
  exact theorem_101a_relative_wiggle_room_collapse n₀ n₀
    (cumLockModulus cycleParams n₀) (n₀ % cumLockModulus cycleParams n₀)
    (h_growth n₀) (le_refl n₀) rfl

theorem theorem_119a_zero_cliff_block_halving_synthesis
    (n₀ : ℕ) (hn3 : 3 ≤ n₀) (hodd : Odd n₀) (h57 : inMod57EightClasses n₀)
    (h_quotas : ∃ k : ℕ, 1 ≤ k ∧
      29 * k ≤ cumNu2 n₀ (19 * k) ∧
      (∀ j < 7, 31 * k ≤
        cumNu2 (TrustedCore.syracuseIter (j * (19 * k))
          (TrustedCore.syracuseIter (19 * k) n₀)) (19 * k))) :
    ∃ (k : ℕ) (cycleParams : ℕ → ℕ × ℕ),
      1 ≤ k ∧
      (∀ i : ℕ, 1 ≤ (cycleParams i).1 ∧ 1 ≤ (cycleParams i).2) ∧
      n₀ < cumLockModulus cycleParams n₀ ∧
      n₀ / cumLockModulus cycleParams n₀ = 0 ∧
      n₀ = n₀ % cumLockModulus cycleParams n₀ ∧
      29 * k ≤ cumNu2 n₀ (19 * k) ∧
      (∀ j < 7, 31 * k ≤
        cumNu2 (TrustedCore.syracuseIter (j * (19 * k))
          (TrustedCore.syracuseIter (19 * k) n₀)) (19 * k)) := by
  obtain ⟨k, hk, h_in, h_ext⟩ := h_quotas
  let cp : ℕ → ℕ × ℕ := fun _ => (1, 1)
  have h_valid : ∀ i : ℕ, 1 ≤ (cp i).1 ∧ 1 ≤ (cp i).2 := fun _ => ⟨le_refl 1, le_refl 1⟩
  obtain ⟨h_lt, h_div0, h_mod⟩ :=
    (theorem_110a_inductive_wiggle_room_pullback n₀ cp h_valid).2
  exact ⟨k, cp, hk, h_valid, h_lt, h_div0, h_mod, h_in, h_ext⟩

end BealeCollatz.ZeroCliffModulusCollapse