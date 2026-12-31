import BealeCollatz.FejerRationalPolynomial
import BealeCollatz.FinalUnconditionalClosure

namespace BealeCollatz.FejerShellClosure

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight
open BealeCollatz.ConcreteFejerGhostBridge BealeCollatz.FejerRationalPolynomial

def log2_3_rat : ℚ := 1584962500721156 / 10 ^ 15

def driftPhase44Rat (B_s x : ℕ) : ℚ := (44 * log2_3_rat - (cumNu2 x 44 : ℚ)) / (200 * (B_s : ℚ) + 1)

noncomputable def driftShiftReal (B_s x : ℕ) : ℝ := (driftPhase44Rat B_s x : ℝ)

noncomputable def driftWindowReal (B_s x : ℕ) : ℝ := 2 * (|driftShiftReal B_s x| + 1)

lemma driftWindowReal_pos (B_s x : ℕ) : 0 < driftWindowReal B_s x := by
  unfold driftWindowReal; have := abs_nonneg (driftShiftReal B_s x); linarith

lemma driftShiftReal_in_window (B_s x : ℕ) : |driftShiftReal B_s x| ≤ driftWindowReal B_s x / 2 := by
  unfold driftWindowReal; linarith

theorem beale_collatz_item8_instantiated_closure
    (E_diag E_cross : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, TrustedCore.collatzIter k x = 1))
    (h_w_tent : ∀ B_s : ℕ, 72 ≤ B_s → ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → 2 * (1 - |driftShiftReal B_s x| / driftWindowReal B_s x) ≤ (fejerRatPoly 200 (driftPhase44Rat B_s x) : ℝ))
    (h_shell_decomp : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s|)
    (h_diag_paired_swap : ∀ B_s : ℕ, 72 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_cross_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ 11 / 201) :
    GlobalConvergenceStatement := by
  exact global_collatz_convergence_of_fejer_weyl
    h_barina
    oddGhostSurvives
    not_oddGhostSurvives_descends
    (fun B_s hB => {
      mainTerm := (286 : ℚ) / 10 ^ 13
      errorTerm := (∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x)) - (286 : ℚ) / 10 ^ 13
      h_nonneg_main := by positivity
      h_majorant := by
        have hsum := rawSurvivorCount_le_weight_sum B_s oddGhostSurvives (fun x => fejerRatPoly 200 (driftPhase44Rat B_s x))
          (fun x _ => fejerRatPoly_nonneg 200 (driftPhase44Rat B_s x))
          (fun x hx hsurv => (fejer_rational_polynomial_shell_closure B_s 200 hB driftPhase44Rat (driftShiftReal B_s) (driftWindowReal B_s) ((286 : ℚ) / 10 ^ 13) ((240 : ℚ) / 2401) ((1 : ℚ) / 2000) (E_diag B_s) (E_cross B_s) (fun y _ => driftWindowReal_pos B_s y) (fun y _ _ => driftShiftReal_in_window B_s y) (h_w_tent B_s hB) le_rfl le_rfl le_rfl (h_shell_decomp B_s hB)).1 x hx hsurv)
        linarith
    })
    (fun k => E_diag k + E_cross k)
    E_diag
    E_cross
    (fun _ => 11 / 201)
    (fun _ => 0)
    (fun _ => 200)
    11
    (fun _ _ => le_rfl)
    (fun B_s hB => (fejer_rational_polynomial_shell_closure B_s 200 hB driftPhase44Rat (driftShiftReal B_s) (driftWindowReal B_s) ((286 : ℚ) / 10 ^ 13) ((240 : ℚ) / 2401) ((1 : ℚ) / 2000) (E_diag B_s) (E_cross B_s) (fun y _ => driftWindowReal_pos B_s y) (fun y _ _ => driftShiftReal_in_window B_s y) (h_w_tent B_s hB) le_rfl le_rfl le_rfl (h_shell_decomp B_s hB)).2)
    (fun _ _ => rfl)
    h_diag_paired_swap
    (fun B_s hB => by simpa using h_cross_weyl B_s hB)
    (fun _ _ => by norm_num)
    (fun _ _ => le_rfl)
    (by norm_num)
    le_rfl
    (fun _ _ => by norm_num)

end BealeCollatz.FejerShellClosure