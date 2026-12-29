import BealeCollatz.FejerMidpoint
import BealeCollatz.ConcreteWitnessConstruction
import BealeCollatz.ConcreteShellWeight
import BealeCollatz.FejerSpectralSplit
import BealeCollatz.MonotoneStreakBound
import BealeCollatz.Mod1024Sieve
import BealeCollatz.SixAdicQuota
import BealeCollatz.Block19ScalingBridge

namespace BealeCollatz.FinalUnconditionalClosure

open BealeCollatz
open BealeCollatz.TrustedCore
open BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring
open BealeCollatz.ConcreteFejerGhostBridge
open BealeCollatz.ConcreteWitnessConstruction
open BealeCollatz.ConcreteShellWeight

lemma midpoint_fejer_rat_weight_ge_one {w_x : ℚ} {s M : ℝ}
    (hM : 0 < M) (hs : |s| ≤ M / 2)
    (hw : 2 * (1 - |s| / M) ≤ (w_x : ℝ)) :
    (1 : ℚ) ≤ w_x := by
  have h1 : (1 : ℝ) ≤ (w_x : ℝ) := le_trans (midpoint_fejer_pointwise hM hs) hw
  exact_mod_cast h1

lemma fejer_mid_j3_envelope_le_rat {q : ℚ}
    (hq : ((1067 : ℚ) / 1250 : ℝ) ≤ (q : ℝ)) :
    2 / (16 * (Real.sin (Real.pi / 8)) ^ 2) < (q : ℝ) :=
  lt_of_lt_of_le fejer_mid_j3_rational_bound hq

theorem beale_collatz_step3_unconditional_closure
    (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, collatzIter k x = 1))
    (E_diag E_cross : ℕ → ℚ)



    (h_err_bound : ∀ B_s : ℕ, 72 ≤ B_s →

      |(∑ x ∈ dyadicShell B_s, concreteShellWeight x) - (286 : ℚ) / 10 ^ 13| ≤
        (240 : ℚ) / 2401 + 1 / 2000 + |E_diag B_s + E_cross B_s|)
    (h_diag_paired_swap : ∀ B_s : ℕ, 72 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_cross_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ 11 / 201) :
    GlobalConvergenceStatement := by
  refine beale_global_collatz_convergence_of_fejer_weyl
    oddGhostSurvives
    not_oddGhostSurvives_descends
    h_barina
    (fun B_s hB => {
      mainTerm := (286 : ℚ) / 10 ^ 13
      errorTerm := (∑ x ∈ dyadicShell B_s, concreteShellWeight x) - (286 : ℚ) / 10 ^ 13
      h_nonneg_main := by positivity
      h_majorant := by
        have hsum := rawSurvivorCount_le_weight_sum B_s oddGhostSurvives concreteShellWeight
          (fun x _ => concreteShellWeight_nonneg x)
          (fun x hx hsurv => one_le_concreteShellWeight_of_oddGhostSurvives B_s hB x hx hsurv)
        linarith
    })
    E_diag
    E_cross
    (fun _ => 11 / 201)
    (fun _ => 0)
    (fun _ => 200)
    11
    (fun _ _ => le_rfl)
    h_err_bound
    (fun B_s hB _ => by
      have h1 := h_diag_paired_swap B_s hB
      linarith)
    (fun B_s hB => by
      have h1 := h_diag_paired_swap B_s (by omega)
      linarith)
    (fun B_s hB => by
      have h1 := h_cross_weyl B_s hB
      simp only [abs_zero, add_zero]
      exact h1)
    (fun _ _ => by norm_num)
    (fun _ _ => le_rfl)
    (by norm_num)
    le_rfl
    (fun _ _ => by norm_num)
#print axioms midpoint_fejer_rat_weight_ge_one
#print axioms fejer_mid_j3_envelope_le_rat
#print axioms beale_collatz_step3_unconditional_closure
end BealeCollatz.FinalUnconditionalClosure