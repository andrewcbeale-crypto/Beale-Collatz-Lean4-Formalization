import BealeCollatz.RatCosAnalyticBound
import BealeCollatz.WaveShellClosure
namespace BealeCollatz.FejerTentDischarge
open scoped BigOperators
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteShellWeight
open BealeCollatz.FejerRatPolyApprox BealeCollatz.RatCosAnalyticBound BealeCollatz.WaveShellClosure
theorem one_le_fejerRatPoly200_of_passes44 {B_s x : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hpass : passes44StepCeiling x = true) :
    (1 : ℚ) ≤ FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) := by
  have h_approx := fejer200_driftPhase44_real_sub_rat_lt_margin hB hx hpass
  have h_split := fejerKernel_diag_offdiag_split 200 (by norm_num) (FejerShellClosure.driftPhase44Rat B_s x : ℝ)
  have h_cos_ge_half : ∀ m ∈ Finset.range 200, ∀ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
      (1 : ℝ) / 2 ≤ Real.cos (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) := by
    intro m hm n hn
    have hm' : m < 200 := Finset.mem_range.mp hm
    have hn' : n < 200 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have h_abs := driftPhase44_offdiag_abs_le_one hB hx hpass hm' hn'
    have h_u_le : |((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)| ≤ 1 := by
        have h_eq : ((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ) =
            (((m : ℚ) - (n : ℚ)) * FejerShellClosure.driftPhase44Rat B_s x : ℝ) := by push_cast; ring
        rw [h_eq]; exact_mod_cast h_abs
    have h_sq : (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)),
          abs_nonneg (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ))]
    have h_taylor : 1 - (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) ^ 2 / 2 ≤
          Real.cos (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) :=
        (Real.one_sub_sq_div_two_le_cos)
    have h_half : (1 : ℝ) / 2 ≤ 1 - (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) ^ 2 / 2 := by linarith
    exact le_trans h_half h_taylor
  have h_sum_ge : (39800 : ℝ) * ((1 : ℝ) / 2) ≤
      ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
        Real.cos (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) := by
    calc (39800 : ℝ) * ((1 : ℝ) / 2)
      _ = ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n), ((1 : ℝ) / 2) := by
          have h_card : ∀ m ∈ Finset.range 200, ((Finset.range 200).filter (fun n => m ≠ n)).card = 199 := by
            intro m hm
            have h_eq : (Finset.range 200).filter (fun n => m ≠ n) = (Finset.range 200).erase m := by
              ext n; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm, and_comm]
            rw [h_eq, Finset.card_erase_of_mem hm, Finset.card_range]
          simp only [Finset.sum_const, nsmul_eq_mul]; push_cast; norm_num
          have h_in : ∑ m ∈ Finset.range 200, (((Finset.range 200).filter (fun n => m ≠ n)).card : ℝ) * ((1 : ℝ) / 2) =
              ∑ m ∈ Finset.range 200, (199 : ℝ) * ((1 : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun m hm => by rw [h_card m hm]; norm_num
          rw [h_in, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; norm_num
      _ ≤ ∑ m ∈ Finset.range 200, ∑ n ∈ (Finset.range 200).filter (fun n => m ≠ n),
            Real.cos (((m : ℝ) - (n : ℝ)) * (FejerShellClosure.driftPhase44Rat B_s x : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => h_cos_ge_half m hm n hn
  have h_fk_ge : (201 : ℝ) / 2 ≤ fejerKernel 200 (FejerShellClosure.driftPhase44Rat B_s x : ℝ) := by
    rw [h_split]
    linarith
  have h_rat_real : (1 : ℝ) ≤ (FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) : ℝ) := by
    have h_abs := abs_lt.mp h_approx
    linarith
  exact_mod_cast h_rat_real
theorem one_le_fejerRatPoly200_of_oddGhostSurvives {B_s x : ℕ} (hB : 72 ≤ B_s) (hx : x ∈ dyadicShell B_s)
    (hsurv : oddGhostSurvives x) : (1 : ℚ) ≤ FejerRationalPolynomial.fejerRatPoly 200 (FejerShellClosure.driftPhase44Rat B_s x) := by
  have h1 : (1 : ℚ) ≤ concreteShellWeight x := one_le_concreteShellWeight_of_oddGhostSurvives B_s hB x hx hsurv
  have hpass : passes44StepCeiling x = true := by
    unfold concreteShellWeight at h1; split_ifs at h1 with hp; exact hp; norm_num at h1
  exact one_le_fejerRatPoly200_of_passes44 hB hx hpass
end BealeCollatz.FejerTentDischarge