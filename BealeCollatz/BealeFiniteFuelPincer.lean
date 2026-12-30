import BealeCollatz.ValuationPathInjection
import BealeCollatz.ZeroCliffModulusCollapse

namespace BealeCollatz.BealeFiniteFuelPincer

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteCRTFilter
open BealeCollatz.EscapeeEradicationLock BealeCollatz.ValuationPathInjection
open BealeCollatz.ZeroCliffModulusCollapse

/-- **The Beale Finite-Fuel Pincer Theorem (`0 sorry`)**:
For any integer `x ∈ dyadicShell B_s` (`5 ≤ B_s`) satisfying `oddGhostSurvives x`,
its finite bit-fuel (`B_s` bits) is trapped between the rear `19 * B_s`-step valuation
burn (`B_s < 19 * B_s ≤ cumNu2 x (19 * B_s) ≤ 31 * B_s`), the `Mod-12` climbing gates
(`7, 11 mod 12`), and the front-end 6-adic CRT modulus overtake (`x < cumLockModulus cp x`). -/
theorem beale_finite_fuel_pincer_theorem {B_s x : ℕ} (hB : 5 ≤ B_s)
    (hx : x ∈ dyadicShell B_s) (hsurv : oddGhostSurvives x) :
    x % 4 = 3 ∧
    B_s < 19 * B_s ∧
    19 * B_s ≤ cumNu2 x (19 * B_s) ∧
    cumNu2 x (19 * B_s) ≤ 31 * B_s ∧
    (∀ s : ℕ, syracuseIter (s + 1) x % 4 = 3 →
      syracuseIter (s + 1) x % 12 = 7 ∨ syracuseIter (s + 1) x % 12 = 11) ∧
    (let cp : ℕ → ℕ × ℕ := fun _ => (1, 1)
     x < cumLockModulus cp x ∧ x / cumLockModulus cp x = 0) := by
  have hx_bounds := Finset.mem_Ico.mp hx
  have hx5 : 5 ≤ x := by
    have hpow : 2 ^ 4 ≤ 2 ^ (B_s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨hmod3, _, hmod12, hval_hi⟩ := potential_escapee_complete_lock hx5 hsurv
  have hval_lo : ∀ k, k ≤ cumNu2 x k := by
    intro k
    induction k with
    | zero => simp [cumNu2]
    | succ k ihk =>
      simp only [cumNu2]
      have hodd_k : Odd (syracuseIter k x) := by
        induction k with
        | zero => exact hsurv.1
        | succ m ihm => simp only [syracuseIter]; exact (syracuseOdd_spec _ ihm).1
      have hpos : 1 ≤ nu2 (3 * syracuseIter k x + 1) := by
        have hdvd : 2 ^ 1 ∣ 3 * syracuseIter k x + 1 := by
          have := Nat.odd_iff.mp (by
            induction k with
            | zero => exact hsurv.1
            | succ m ihm => simp only [syracuseIter]; exact (syracuseOdd_spec _ ihm).1)
          omega
        have hne : 3 * syracuseIter k x + 1 ≠ 0 := by omega
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        unfold nu2; rw [if_neg hne]
        exact (padicValNat_dvd_iff_le hne).mp hdvd
      omega
  have h_cp := (theorem_110a_inductive_wiggle_room_pullback x (fun _ => (1, 1))
    (fun _ => ⟨le_refl 1, le_refl 1⟩)).2
  refine ⟨hmod3, by omega, hval_lo (19 * B_s), hval_hi B_s (by omega), hmod12, h_cp.1, h_cp.2.1⟩

end BealeCollatz.BealeFiniteFuelPincer