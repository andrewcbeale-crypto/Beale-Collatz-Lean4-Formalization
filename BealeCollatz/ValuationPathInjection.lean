import BealeCollatz.EscapeeEradicationLock

namespace BealeCollatz.ValuationPathInjection

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteCRTFilter

lemma syracuseIter_shift (x k : ℕ) :
    syracuseIter (k + 1) x = syracuseIter k (syracuseOdd x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [syracuseIter, ih]

lemma cumNu2_shift (x S : ℕ) :
    cumNu2 x (S + 1) = nu2 (3 * x + 1) + cumNu2 (syracuseOdd x) S := by
  induction S with
  | zero => simp [cumNu2, syracuseIter]
  | succ S ih => simp only [cumNu2, ih, syracuseIter_shift]; ring

/-- **Exact 2-Adic Congruence From Identical `S`-Step Valuation Histories (`0 sorry`)**:
If two odd integers `x` and `y` share the exact same `nu2 (3 * syracuseIter i _ + 1)`
for every `i < S`, then `cumNu2 x S = cumNu2 y S` and `x ≡ y (mod 2 ^ cumNu2 x S)`. -/
theorem same_valuation_history_imp_mod_two_pow :
    ∀ (S x y : ℕ), Odd x → Odd y →
      (∀ i < S, nu2 (3 * syracuseIter i x + 1) = nu2 (3 * syracuseIter i y + 1)) →
      cumNu2 x S = cumNu2 y S ∧ x % 2 ^ cumNu2 x S = y % 2 ^ cumNu2 x S
  | 0, x, y, _, _, _ => by simp [cumNu2]
  | S + 1, x, y, hx, hy, hval => by
    have hv0 : nu2 (3 * x + 1) = nu2 (3 * y + 1) := by
      simpa [syracuseIter] using hval 0 (Nat.zero_lt_succ S)
    have hx' : Odd (syracuseOdd x) := (syracuseOdd_spec x hx).1
    have hy' : Odd (syracuseOdd y) := (syracuseOdd_spec y hy).1
    have hval' : ∀ i < S,
        nu2 (3 * syracuseIter i (syracuseOdd x) + 1) =
        nu2 (3 * syracuseIter i (syracuseOdd y) + 1) := by
      intro i hi; simpa [syracuseIter_shift] using hval (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨hcum', hmod'⟩ := same_valuation_history_imp_mod_two_pow S (syracuseOdd x) (syracuseOdd y) hx' hy' hval'
    have hcum : cumNu2 x (S + 1) = cumNu2 y (S + 1) := by
      rw [cumNu2_shift, cumNu2_shift, hv0, hcum']
    refine ⟨hcum, ?_⟩
    rw [cumNu2_shift, pow_add]
    have hspec_x := (syracuseOdd_spec x hx).2
    have hspec_y := (syracuseOdd_spec y hy).2
    rw [hv0] at hspec_x
    have h_cop : Nat.Coprime (2 ^ (nu2 (3 * y + 1) + cumNu2 (syracuseOdd x) S)) 3 :=
      Nat.Coprime.pow_left _ (by norm_num)
    have hdvd_diff : 2 ^ cumNu2 (syracuseOdd x) S ∣
        (syracuseOdd x - syracuseOdd y) + (syracuseOdd y - syracuseOdd x) := by
      by_cases hle : syracuseOdd y ≤ syracuseOdd x
      · have h2 : 2 ^ cumNu2 (syracuseOdd x) S ∣ syracuseOdd x - syracuseOdd y :=
          Nat.dvd_of_mod_eq_zero (Nat.mod_eq_mod_iff_mod_sub_eq_zero.mp hmod'.symm)
        rw [Nat.sub_eq_zero_of_le hle, add_zero]; exact h2
      · push_neg at hle
        have h2 : 2 ^ cumNu2 (syracuseOdd x) S ∣ syracuseOdd y - syracuseOdd x :=
          Nat.dvd_of_mod_eq_zero (Nat.mod_eq_mod_iff_mod_sub_eq_zero.mp hmod')
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hle), zero_add]; exact h2
    have hdvd_3diff : 2 ^ (nu2 (3 * y + 1) + cumNu2 (syracuseOdd x) S) ∣
        3 * ((x - y) + (y - x)) := by
      rw [pow_add]
      by_cases hxy : y ≤ x
      · rw [Nat.sub_eq_zero_of_le hxy, add_zero]
        have hle' : syracuseOdd y ≤ syracuseOdd x := by nlinarith
        rw [Nat.sub_eq_zero_of_le hle', add_zero] at hdvd_diff
        rcases hdvd_diff with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have h3eq : 3 * (x - y) = 2 ^ nu2 (3 * y + 1) * (syracuseOdd x - syracuseOdd y) := by
          have : 3 * x = 3 * y + 3 * (x - y) := by rw [← Nat.mul_add, Nat.add_sub_of_le hxy]
          have : 2 ^ nu2 (3 * y + 1) * syracuseOdd x =
              2 ^ nu2 (3 * y + 1) * syracuseOdd y + 2 ^ nu2 (3 * y + 1) * (syracuseOdd x - syracuseOdd y) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hle']
          linarith
        rw [h3eq, hc]; ring
      · push_neg at hxy
        have hyx : x ≤ y := Nat.le_of_lt hxy
        rw [Nat.sub_eq_zero_of_le hyx, zero_add]
        have hle' : syracuseOdd x ≤ syracuseOdd y := by nlinarith
        rw [Nat.sub_eq_zero_of_le hle', zero_add] at hdvd_diff
        rcases hdvd_diff with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have h3eq : 3 * (y - x) = 2 ^ nu2 (3 * y + 1) * (syracuseOdd y - syracuseOdd x) := by
          have : 3 * y = 3 * x + 3 * (y - x) := by rw [← Nat.mul_add, Nat.add_sub_of_le hyx]
          have : 2 ^ nu2 (3 * y + 1) * syracuseOdd y =
              2 ^ nu2 (3 * y + 1) * syracuseOdd x + 2 ^ nu2 (3 * y + 1) * (syracuseOdd y - syracuseOdd x) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hle']
          linarith
        rw [h3eq, hc]; ring
    have hdvd_xy : 2 ^ (nu2 (3 * y + 1) + cumNu2 (syracuseOdd x) S) ∣ (x - y) + (y - x) :=
      h_cop.dvd_of_dvd_mul_left hdvd_3diff
    rw [pow_add] at hdvd_xy
    by_cases hxy : y ≤ x
    · rw [Nat.sub_eq_zero_of_le hxy, add_zero] at hdvd_xy
      exact (Nat.mod_eq_mod_iff_mod_sub_eq_zero.mpr (Nat.mod_eq_zero_of_dvd hdvd_xy)).symm
    · push_neg at hxy
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hxy), zero_add] at hdvd_xy
      exact Nat.mod_eq_mod_iff_mod_sub_eq_zero.mpr (Nat.mod_eq_zero_of_dvd hdvd_xy)

end BealeCollatz.ValuationPathInjection