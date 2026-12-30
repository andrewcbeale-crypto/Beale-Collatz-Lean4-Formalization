import BealeCollatz.ZeroCliffShellBridge
import BealeCollatz.MultiBlockLinearDrop
import BealeCollatz.Step6Mod1024SurvivorElimination
namespace BealeCollatz.ConcreteCRTFilter
open Classical
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight
open BealeCollatz.MultiBlockLinearDrop BealeCollatz.Step6Mod1024SurvivorElimination
open BealeCollatz.ZeroCliffShellBridge
def concreteCRTSurvivor (_B_s x : ℕ) : Prop :=
  Odd x ∧
  ¬ (32 ≤ cumNu2 x 19 ∨ 62 ≤ cumNu2 x 38 ∨ 92 ≤ cumNu2 x 57 ∨
     122 ≤ cumNu2 x 76 ∨ 152 ≤ cumNu2 x 95 ∨ 182 ≤ cumNu2 x 114) ∧
  ¬ ∃ (q k m S C j : ℕ), 1 ≤ q ∧ k < 512 ∧ x = 1024 * q + (2 * k + 1) ∧
      3 ^ m < 2 ^ S ∧ C < (2 ^ S - 3 ^ m) * 1024 ∧ 2 ^ S * collatzIter j x = 3 ^ m * x + C
theorem oddGhostSurvives_imp_concreteCRTSurvivor
    {B_s x : ℕ} (hB : 2 ≤ B_s) (hx : x ∈ dyadicShell B_s) (hsurv : oddGhostSurvives x) :
    concreteCRTSurvivor B_s x := by
  have hx_bounds := Finset.mem_Ico.mp hx
  have hx2 : 2 ≤ x := by
    have hpow : 2 ^ 1 ≤ 2 ^ (B_s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hsurv.1, ?_, ?_⟩
  · intro h_drop
    exact not_ghostSurvives_block19_j1_to_j6 hsurv.1 hx2 h_drop hsurv.2
  · rintro ⟨q, k, m, S, C, j, hq, hk, hdecomp, hpow, hC, haff⟩
    exact not_ghostSurvives_of_mod1024_affine_drop x q k m S C j hq hk hdecomp hpow hC haff hsurv.2
theorem beale_collatz_concrete_crt_sieve_closure
    (h_card : ∀ B_s : ℕ, 2 ≤ B_s → rawSurvivorCount B_s (concreteCRTSurvivor B_s) < 1) :
    GlobalConvergenceStatement := by
  exact beale_collatz_zero_cliff_crt_shell_closure concreteCRTSurvivor
    (fun _ hB _ hx hsurv => oddGhostSurvives_imp_concreteCRTSurvivor hB hx hsurv)
    h_card
end BealeCollatz.ConcreteCRTFilter
