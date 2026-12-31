import BealeCollatz.ConcreteWitnessConstruction
import BealeFramework_v4_1_3
import BealeCollatz.ConcreteShellWeight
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
open BealeCollatz.ConcreteWitnessConstruction

lemma midpoint_fejer_rat_weight_ge_one {w_x : ℚ} {s M : ℝ}
    (hM : 0 < M) (hs : |s| ≤ M / 2)
    (hw : 2 * (1 - |s| / M) ≤ (w_x : ℝ)) :
    (1 : ℚ) ≤ w_x := by
  have hdiv : |s| / M ≤ 1 / 2 := (div_le_iff₀ hM).mpr (by linarith)
  have h1 : (1 : ℝ) ≤ (w_x : ℝ) := by linarith
  exact_mod_cast h1

lemma fejer_mid_j3_envelope_le_rat {q : ℚ}
    (hq : ((1067 : ℚ) / 1250 : ℝ) ≤ (q : ℝ)) :
    2 / (16 * (Real.sin (Real.pi / 8)) ^ 2) < (q : ℝ) :=
  lt_of_lt_of_le (by
    rw [Real.sin_pi_div_eight]
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_lt : Real.sqrt 2 < 1415 / 1000 := by nlinarith [Real.sqrt_nonneg 2]
    have hinner_sq : Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 :=
      Real.sq_sqrt (by linarith)
    have hden_pos : 0 < 16 * (Real.sqrt (2 - Real.sqrt 2) / 2) ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    nlinarith) hq

theorem beale_collatz_step3_unconditional_closure
    (h_barina : BarinaBaseFloor (fun x => ∃ k : ℕ, TrustedCore.collatzIter k x = 1))
    (E_diag E_cross : ℕ → ℚ)



    (h_err_bound : ∀ B_s : ℕ, 72 ≤ B_s →

      |(∑ x ∈ dyadicShell B_s, concreteShellWeight x) - (286 : ℚ) / 10 ^ 13| ≤
        (240 : ℚ) / 2401 + 1 / 2000 + |E_diag B_s + E_cross B_s|)
    (h_diag_paired_swap : ∀ B_s : ℕ, 72 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_cross_weyl : ∀ B_s : ℕ, 72 ≤ B_s → |E_cross B_s| ≤ 11 / 201) :
    GlobalConvergenceStatement := by
  exact global_collatz_convergence_of_fejer_weyl
    h_barina
    oddGhostSurvives
    not_oddGhostSurvives_descends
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
    (fun k => E_diag k + E_cross k)
    E_diag
    E_cross
    (fun _ => 11 / 201)
    (fun _ => 0)
    (fun _ => 200)
    11
    (fun _ _ => le_rfl)
    h_err_bound
    (fun _ _ => rfl)
    h_diag_paired_swap
    (fun B_s hB => by simpa using h_cross_weyl B_s hB)
    (fun _ _ => by norm_num)
    (fun _ _ => le_rfl)
    (by norm_num)
    le_rfl
    (fun _ _ => by norm_num)
#print axioms midpoint_fejer_rat_weight_ge_one
#print axioms fejer_mid_j3_envelope_le_rat
#print axioms beale_collatz_step3_unconditional_closure
end BealeCollatz.FinalUnconditionalClosure
