import BealeCollatz.ZeroBaseFloorUnification
namespace BealeCollatz.FourBandFourierIdentity
open scoped BigOperators
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteShellWeight BealeCollatz.FejerRationalPolynomial
open BealeCollatz.FejerShellClosure BealeCollatz.WeylBoundaryTruncation
open BealeCollatz.ZeroBaseFloorUnification
def shellMarginResidual (E_low E_twin E_wolf E_cross : ℕ → ℚ) (B_s : ℕ) : ℚ :=
  (∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x)) -
    (286 : ℚ) / 10 ^ 13 - E_low B_s - (E_twin B_s + E_wolf B_s) - E_cross B_s
theorem four_band_identity_exact (E_low E_twin E_wolf E_cross : ℕ → ℚ) (B_s : ℕ) :
    ∑ x ∈ dyadicShell B_s, fejerRatPoly 200 (driftPhase44Rat B_s x) =
      (286 : ℚ) / 10 ^ 13 + E_low B_s + shellMarginResidual E_low E_twin E_wolf E_cross B_s +
        (E_twin B_s + E_wolf B_s) + E_cross B_s := by
  unfold shellMarginResidual
  ring
theorem beale_collatz_phaseB_four_band_eliminated_closure
    (E_low E_twin E_wolf E_cross : ℕ → ℚ)
    (h_barina : BarinaBaseFloor (fun k n => collatzIter k n))
    (h_low : ∀ B_s : ℕ, 72 ≤ B_s → |E_low B_s| ≤ (240 : ℚ) / 2401)
    (h_margin_res : ∀ B_s : ℕ, 72 ≤ B_s → |shellMarginResidual E_low E_twin E_wolf E_cross B_s| ≤ (1 : ℚ) / 2000)
    (h_twin : ∀ B_s : ℕ, 72 ≤ B_s → (|E_twin B_s| : ℝ) ≤ |Real.cos (Real.pi * (((3 ^ B_s : ℕ) : ℝ) / 4))|)
    (h_wolf : ∀ B_s : ℕ, 72 ≤ B_s → |E_wolf B_s| ≤ (LoneWolfMeasureBound.loneWolfStep 44).1 + (LoneWolfMeasureBound.loneWolfStep 44).2)
    (h_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ (11 : ℚ) / 201 + |weylBoundaryTrunc B_s|) :
    GlobalConvergenceStatement := by
  exact beale_collatz_phaseA_unified_1_to_infty_closure
    E_low (shellMarginResidual E_low E_twin E_wolf E_cross) E_twin E_wolf E_cross
    h_barina
    (fun B_s _ => four_band_identity_exact E_low E_twin E_wolf E_cross B_s)
    h_low h_margin_res h_twin h_wolf h_weyl
end BealeCollatz.FourBandFourierIdentity
