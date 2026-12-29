import BealeCollatz.GlobalClosureStatement
import BealeCollatz.ConcreteSurvivorWiring
import BealeCollatz.ConcreteShellWeight
namespace BealeCollatz.ZeroBaseFloorClosure
open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight
lemma collatzStep_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzStep n := by unfold collatzStep; split_ifs <;> omega
lemma collatzIter_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzIter k n := by
  induction k with | zero => exact hn | succ k ih => simpa [collatzIter] using collatzStep_pos ih
theorem beale_collatz_zero_base_floor_closure
    (w : ℕ → ℕ → ℚ) (E_diag E_cross : ℕ → ℚ)
    (h_w_nonneg : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, 0 ≤ w B_s x)
    (h_w_surv : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, oddGhostSurvives x → (1 : ℚ) ≤ w B_s x)
    (h_err_bound : ∀ B_s : ℕ, 2 ≤ B_s → |(∑ x ∈ dyadicShell B_s, w B_s x) - (286 : ℚ) / 10 ^ 13| ≤ (240 : ℚ) / 2401 + 1 / 2000 + |E_diag B_s + E_cross B_s|)
    (h_diag : ∀ B_s : ℕ, 2 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_cross : ∀ B_s : ℕ, 2 ≤ B_s → |E_cross B_s| ≤ 58 / 1000) :
    GlobalConvergenceStatement := by
  intro n hn; induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, rfl⟩
    · have hn2 : 2 ≤ n := by omega
      by_cases heven : n % 2 = 0
      · obtain ⟨k, hk⟩ := ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
        have hstep1 : collatzIter 1 n = n / 2 := by unfold collatzIter collatzStep; simp [heven]
        exact ⟨k + 1, by rw [Nat.add_comm, trusted_collatzIter_add, hstep1, hk]⟩
      · have hodd : n % 2 = 1 := by omega
        have hB : 2 ≤ Nat.log2 n + 1 := by have := Nat.le_log2 (by omega) hn2; omega
        have hmem : n ∈ dyadicShell (Nat.log2 n + 1) := mem_dyadicShell_log2_succ (by omega)
        have h_lt_one : ∑ x ∈ dyadicShell (Nat.log2 n + 1), w (Nat.log2 n + 1) x < 1 := by
          have he := (abs_le.mp (h_err_bound (Nat.log2 n + 1) hB)).2
          have htri := abs_add_le (E_diag (Nat.log2 n + 1)) (E_cross (Nat.log2 n + 1))
          have hd := h_diag (Nat.log2 n + 1) hB; have hc := h_cross (Nat.log2 n + 1) hB
          have hnum : (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + 1 / 2000 + 840 / 1000 + 58 / 1000 < 1 := by norm_num
          linarith
        have hzero := rawSurvivorCount_eq_zero_of_weight_lt_one (Nat.log2 n + 1) oddGhostSurvives (w (Nat.log2 n + 1)) (h_w_nonneg _ hB) (h_w_surv _ hB) h_lt_one
        have hng : ¬ ghostSurvives n := fun hg => not_survives_of_rawSurvivorCount_eq_zero _ _ hzero n hmem ⟨Nat.odd_iff.mpr hodd, hg⟩
        unfold ghostSurvives at hng; push_neg at hng; obtain ⟨j, hj⟩ := hng
        obtain ⟨k, hk⟩ := ih (collatzIter j n) hj (collatzIter_pos j hn)
        exact ⟨k + j, by rw [Nat.add_comm, trusted_collatzIter_add, hj, hk]⟩
end BealeCollatz.ZeroBaseFloorClosure
