import BealeCollatz.WeylShiftEnvelope
namespace BealeCollatz.WeylCarryGeometricBound
open BealeCollatz.WeylShiftEnvelope
theorem weyl_geometric_shift_le_11_201 (H : ℕ) (hH : 200 ≤ H) (s_inv : ℚ) (hs : 1 / 11 ≤ s_inv) :
    (1 : ℚ) / (((H : ℚ) + 1) * s_inv) ≤ 11 / 201 := by
  have hH_rat : (201 : ℚ) ≤ (H : ℚ) + 1 := by exact_mod_cast Nat.add_le_add_right hH 1
  have hprod : (201 : ℚ) / 11 ≤ ((H : ℚ) + 1) * s_inv := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
theorem weyl_cross_envelope_of_sin_floor (W_env R_trunc E_cross : ℕ → ℚ) (H : ℕ → ℕ) (s_inv : ℕ → ℚ)
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ W_env B_s + |R_trunc B_s|)
    (h_geom : ∀ B_s : ℕ, 72 ≤ B_s → W_env B_s ≤ (1 : ℚ) / (((H B_s : ℚ) + 1) * s_inv B_s))
    (hH : ∀ B_s : ℕ, 72 ≤ B_s → 200 ≤ H B_s)
    (hs : ∀ B_s : ℕ, 72 ≤ B_s → 1 / 11 ≤ s_inv B_s)
    (h_trunc : ∀ B_s : ℕ, 72 ≤ B_s → |R_trunc B_s| ≤ 3 / 1000) :
    ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ 58 / 1000 := by
  intro B_s hB
  have h1 := h_weyl B_s hB
  have h2 := h_geom B_s hB
  have h3 := weyl_geometric_shift_le_11_201 (H B_s) (hH B_s hB) (s_inv B_s) (hs B_s hB)
  have h4 := h_trunc B_s hB
  linarith
end BealeCollatz.WeylCarryGeometricBound
