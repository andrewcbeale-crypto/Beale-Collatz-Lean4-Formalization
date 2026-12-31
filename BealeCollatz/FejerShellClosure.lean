import BealeCollatz.FejerRationalPolynomial
import BealeCollatz.FinalUnconditionalClosure
namespace BealeCollatz.FejerShellClosure
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight BealeCollatz.FejerRationalPolynomial BealeCollatz.FinalUnconditionalClosure
def log2_3_rat : ℚ := 1584962500721156 / 10 ^ 15
def driftPhase44Rat (B_s x : ℕ) : ℚ := (44 * log2_3_rat - (cumNu2 x 44 : ℚ)) / (200 * (B_s : ℚ) + 1)
noncomputable def driftShiftReal (B_s x : ℕ) : ℝ := (driftPhase44Rat B_s x : ℝ)
noncomputable def driftWindowReal (B_s x : ℕ) : ℝ := 2 * (|driftShiftReal B_s x| + 1)
lemma driftWindowReal_pos (B_s x : ℕ) : 0 < driftWindowReal B_s x := by unfold driftWindowReal; have := abs_nonneg (driftShiftReal B_s x); linarith
lemma driftShiftReal_in_window (B_s x : ℕ) : |driftShiftReal B_s x| ≤ driftWindowReal B_s x / 2 := by unfold driftWindowReal; linarith
theorem beale_collatz_item8_instantiated_closure
    (E_diag E_cross : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun x => Exists (fun k : ℕ => TrustedCore.collatzIter k x = 1)))
    (h_w_tent : ∀ B_s : ℕ, 72 ≤ B_s → ∀ x ∈ dyadicShell B_s, passes44StepCeiling x = true → 2 * (1 - |driftShiftReal B_s x| / driftWindowReal B_s x) ≤ (fejerRatPoly 200 (driftPhase44Rat B_s x) : ℝ))
    (h_shell_decomp : ∀ B_s : ℕ, 72 ≤ B_s → ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) ≤ (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + (1 : ℚ) / 2000 + |E_diag B_s + E_cross B_s|)
    (h_diag_paired_swap : ∀ B_s : ℕ, 72 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_cross_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ 58 / 1000) :
    GlobalClosureStatement.GlobalConvergenceStatement := by
  refine beale_collatz_step3_unconditional_closure (fun b x => fejerRatPoly 200 (driftPhase44Rat b x)) E_diag E_cross h_barina
    (fun B_s _ x _ => fejerRatPoly_nonneg 200 (driftPhase44Rat B_s x))
    (fun B_s hB => (fejer_rational_polynomial_shell_closure B_s 200 hB driftPhase44Rat (driftShiftReal B_s) (driftWindowReal B_s) ((286 : ℚ) / 10 ^ 13) ((240 : ℚ) / 2401) ((1 : ℚ) / 2000) (E_diag B_s) (E_cross B_s) (fun x _ => driftWindowReal_pos B_s x) (fun x _ _ => driftShiftReal_in_window B_s x) (h_w_tent B_s hB) le_rfl le_rfl le_rfl (h_shell_decomp B_s hB)).1)
    (fun B_s hB => (fejer_rational_polynomial_shell_closure B_s 200 hB driftPhase44Rat (driftShiftReal B_s) (driftWindowReal B_s) ((286 : ℚ) / 10 ^ 13) ((240 : ℚ) / 2401) ((1 : ℚ) / 2000) (E_diag B_s) (E_cross B_s) (fun x _ => driftWindowReal_pos B_s x) (fun x _ _ => driftShiftReal_in_window B_s x) (h_w_tent B_s hB) le_rfl le_rfl le_rfl (h_shell_decomp B_s hB)).2)
    h_diag_paired_swap h_cross_weyl
end BealeCollatz.FejerShellClosure
