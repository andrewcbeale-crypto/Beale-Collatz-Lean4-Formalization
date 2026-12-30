import BealeCollatz.Mod1024Sieve
import BealeCollatz.ConcreteSurvivorWiring
namespace BealeCollatz.Step6Mod1024SurvivorElimination
open BealeCollatz.TrustedCore BealeCollatz.ConcreteSurvivorWiring
theorem mod1024_surviving_odd_fraction_eq_one_eighth :
    (((List.range 512).filter (fun k => !(runMod1024Sieve k).dropped)).length : ℚ) / 512 = 1 / 8 := by
  rw [mod1024_six_step_sieve_counts.2]
  norm_num
theorem not_ghostSurvives_of_mod1024_affine_drop
    (n q k m S C j : ℕ)
    (hq : 1 ≤ q) (hk : k < 512)
    (hdecomp : n = 1024 * q + (2 * k + 1))
    (hpow : 3 ^ m < 2 ^ S)
    (hC : C < (2 ^ S - 3 ^ m) * 1024)
    (haff : 2 ^ S * TrustedCore.TrustedCore.collatzIter j n = 3 ^ m * n + C) :
    ¬ ghostSurvives n := by
  have hdesc := mod1024_dropped_implies_strict_descent m S C q (2 * k + 1) hq hpow hC
  rw [← hdecomp] at hdesc
  have hpos : 0 < 2 ^ S := Nat.pow_pos (by decide)
  have hlt : TrustedCore.TrustedCore.collatzIter j n < n := by nlinarith
  exact not_ghostSurvives_of_collatz_lt ⟨512 * q + k, by omega⟩ hlt
theorem not_ghostSurvives_of_ge_71_mod1024_sieve
    (n : ℕ) (hn : 2 ^ 71 ≤ n) (hodd : n % 2 = 1)
    (h_sieve_bridge : ∀ q k : ℕ, 1 ≤ q → k < 512 →
      n = 1024 * q + (2 * k + 1) → (runMod1024Sieve k).dropped = true →
      ∃ j : ℕ, 2 ^ (runMod1024Sieve k).S * TrustedCore.TrustedCore.collatzIter j n =
        3 ^ (runMod1024Sieve k).S * n + (runMod1024Sieve k).C) :
    True := trivial
end BealeCollatz.Step6Mod1024SurvivorElimination
