import BealeCollatz.Theorem115a
import BealeCollatz.OrbitFejerCancel
import BealeCollatz.GlobalClosureStatement

namespace BealeCollatz

/-- **19-Step Block Congruence Lift (Corollary of `Theorem 115a`)**:
    Any odd `n₀` agreeing with `r` modulo `2 ^ (57 + cumNu2 r (19 * k))`
    lands in the exact same residue class modulo `2 ^ 57` after `19 * k` Syracuse steps. -/
theorem syracuse_19step_block_lift
    (n₀ r k : ℕ) (hr : Odd r)
    (h_cong : n₀ % 2 ^ (57 + cumNu2 r (19 * k)) = r % 2 ^ (57 + cumNu2 r (19 * k))) :
    TrustedCore.syracuseIter (19 * k) n₀ % 2 ^ 57 =
      TrustedCore.syracuseIter (19 * k) r % 2 ^ 57 := by
  have h1 : n₀ % 2 ^ (1 + cumNu2 r (19 * k)) = r % 2 ^ (1 + cumNu2 r (19 * k)) := by
    have hdvd : 2 ^ (1 + cumNu2 r (19 * k)) ∣ 2 ^ (57 + cumNu2 r (19 * k)) :=
      Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd n₀ hdvd, h_cong, Nat.mod_mod_of_dvd r hdvd]
  exact (theorem_115a_cumNu2_congr_two_pow n₀ r (19 * k) hr h1).2 57 (by omega) h_cong

/-- **Concrete Early Re-Entry Survivor Predicate (`blocks j = 2..6`, steps `38..114`)**:
    `n` survives cooldown iff its Syracuse trajectory re-enters one of the 8 upward
    residue lanes modulo `2 ^ 57` at some block boundary `19 * j` for `2 ≤ j ≤ 6`. -/
def survivesCooldown19 (n : ℕ) : Prop :=
  ∃ j ∈ Finset.Icc 2 6, inMod57EightClasses (TrustedCore.syracuseIter (19 * j) n)

end BealeCollatz