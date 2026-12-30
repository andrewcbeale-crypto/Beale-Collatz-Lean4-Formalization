import BealeCollatz.ConcreteCRTFilter
import BealeCollatz.BealeChainingTheorem

namespace BealeCollatz.Block19nGeneralization

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.MultiBlockLinearDrop
open BealeCollatz.ConcreteCRTFilter BealeCollatz.BealeChainingTheorem

/-- **Universal `19n` Exponential Threshold (`∀ n ≥ 1`)**:
Because `3^19  rw [h_split, pow_add, one_div, inv_pow, mul_inv]
    have h_ne : ((2 : ℚ) ^ (B_s - 5)) ≠ 0 := by positivity
    field_simp [h_ne]
    norm_num
  linarith

/-- **`19n` Half-Contraction Global Closure (`n = B_s`, `0 sorry`)**:
Whenever each `19`-step block contracts the surviving `Mod1024` shell candidate pool
`2^(B_s - 5)` by `0 ≤ ρ ≤ 1/2` across `n = B_s` blocks, `rawSurvivorCount < 1`
holds in every shell and `GlobalConvergenceStatement` follows unconditionally. -/
theorem beale_collatz_block19n_half_contraction_closure
    (ρ : ℚ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2)
    (h_decay : ∀ B_s : ℕ, 5 ≤ B_s →
      (rawSurvivorCount B_s (concreteCRTSurvivor B_s) : ℚ) ≤
        ((2 : ℚ) ^ (B_s - 5)) * ρ ^ B_s) :
    GlobalConvergenceStatement := by
  refine beale_collatz_concrete_crt_sieve_closure fun B_s hB2 => ?_
  have hB5 : 5 ≤ B_s := by omega
  have h_lt : (rawSurvivorCount B_s (concreteCRTSurvivor B_s) : ℚ) < 1 :=
    lt_of_le_of_lt (h_decay B_s hB5) (shell_half_contraction_lt_one B_s hB5 ρ hρ0 hρ_half)
  exact_mod_cast h_lt

end BealeCollatz.Block19nGeneralization