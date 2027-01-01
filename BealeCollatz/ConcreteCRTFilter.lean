import BealeCollatz.ShellDefs
import BealeCollatz.ZeroCliffShellBridge
import BealeCollatz.MultiBlockLinearDrop
import BealeCollatz.Step6Mod1024SurvivorElimination
import BealeCollatz.BealeChainingTheorem

namespace BealeCollatz.ConcreteCRTFilter

open Classical
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight
open BealeCollatz.MultiBlockLinearDrop BealeCollatz.Step6Mod1024SurvivorElimination
open BealeCollatz.ZeroCliffShellBridge BealeCollatz.BealeChainingTheorem

/-- **One-Step `1 (mod 4)` Chain-Merge Elimination (`x = 4k + 1 ≥ 5`)**:
Because `syracuseOdd (4k + 1) = syracuseOdd k`, every `1 (mod 4)` integer `x ≥ 5`
drops strictly below `x` in a single accelerated step (`¬ ghostSurvives x`). -/
theorem not_ghostSurvives_of_mod_four_eq_one {x : ℕ} (hx5 : 5 ≤ x) (hmod : x % 4 = 1) :
    ¬ ghostSurvives x := by
  intro hsurv
  have hodd : Odd x := Nat.odd_iff.mpr (by omega)
  have hspec := (syracuseOdd_spec x hodd).2
  have h4 : 4 ≤ 2 ^ nu2 (3 * x + 1) := by
    have hdvd : 2 ^ 2 ∣ 3 * x + 1 := by omega
    have hne : 3 * x + 1 ≠ 0 := by omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle : 2 ≤ nu2 (3 * x + 1) := by
      unfold nu2
      rw [if_neg hne]
      exact (padicValNat_dvd_iff_le hne).mp hdvd
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ nu2 (3 * x + 1) := Nat.pow_le_pow_right (by norm_num) hle
  have hlt : syracuseIter 1 x < x := by
    simp only [syracuseIter]
    nlinarith
  exact hsurv ⟨1, hlt⟩

/-- **Universal `19n` (`n = 1 → ∞`) Concrete CRT Survivor Predicate**:
    Replaces the finite `19..114` six-block ceiling with universal `19 * n` valuation
    quotas `∀ n ≥ 1, 3^(19*n) ≤ x → cumNu2 x (19*n) ≤ 31*n`. -/
def concreteCRTSurvivor (_B_s x : ℕ) : Prop :=
  Odd x ∧
  x % 4 = 3 ∧
  (∀ n : ℕ, 1 ≤ n → 3 ^ (19 * n) ≤ x → cumNu2 x (19 * n) ≤ 31 * n) ∧
  ¬ ∃ (q k m S C j : ℕ), 1 ≤ q ∧ k < 512 ∧ x = 1024 * q + (2 * k + 1) ∧
      3 ^ m < 2 ^ S ∧ C < (2 ^ S - 3 ^ m) * 1024 ∧ 2 ^ S * TrustedCore.collatzIter j x = 3 ^ m * x + C

theorem oddGhostSurvives_imp_concreteCRTSurvivor
    {B_s x : ℕ} (hB : 2 ≤ B_s) (hx : x ∈ dyadicShell B_s) (hsurv : oddGhostSurvives x) :
    concreteCRTSurvivor B_s x := by
  have hx_bounds := Finset.mem_Ico.mp hx
  have hx2 : 2 ≤ x := by
    have hpow : 2 ^ 1 ≤ 2 ^ (B_s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmod3 : x % 4 = 3 := by
    have hodd_mod : x % 2 = 1 := Nat.odd_iff.mp hsurv.1
    by_cases h1 : x % 4 = 1
    · exfalso
      have hx5 : 5 ≤ x := by omega
      exact not_ghostSurvives_of_mod_four_eq_one hx5 h1 hsurv.2
    · omega
  refine ⟨hsurv.1, hmod3, ?_, ?_⟩
  · intro n hn h_large
    by_contra hgt
    have hnu : 31 * n + 1 ≤ cumNu2 x (19 * n) := by omega
    exact not_ghostSurvives_of_19n_linear_drop hsurv.1 hn h_large hnu hsurv.2
  · rintro ⟨q, k, m, S, C, j, hq, hk, hdecomp, hpow, hC, haff⟩
    exact not_ghostSurvives_of_mod1024_affine_drop x q k m S C j hq hk hdecomp hpow hC haff hsurv.2

theorem beale_collatz_concrete_crt_sieve_closure
    (h_card : ∀ B_s : ℕ, 2 ≤ B_s → rawSurvivorCount B_s (concreteCRTSurvivor B_s) < 1) :
    GlobalConvergenceStatement := by
  exact beale_collatz_zero_cliff_crt_shell_closure concreteCRTSurvivor
    (fun _ hB _ hx hsurv => oddGhostSurvives_imp_concreteCRTSurvivor hB hx hsurv)
    h_card

end BealeCollatz.ConcreteCRTFilter
