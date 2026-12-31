import BealeCollatz.GlobalClosureStatement
import BealeCollatz.ConcreteSurvivorWiring
import BealeCollatz.ConcreteShellWeight

namespace BealeCollatz.ZeroBaseFloorClosure

open BealeCollatz BealeCollatz.TrustedCore BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring BealeCollatz.ConcreteShellWeight

lemma collatzStep_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ TrustedCore.collatz n := by
  unfold TrustedCore.collatz
  split_ifs <;> omega

lemma collatzIter_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ TrustedCore.collatzIter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (collatzStep_pos hn)

private lemma rawSurvivorCount_eq_zero_of_lt_one
    (B_s : ℕ) (S : ℕ → Prop) [DecidablePred S] (w : ℕ → ℚ)
    (h_w_nonneg : ∀ x ∈ dyadicShell B_s, 0 ≤ w x)
    (h_w_surv : ∀ x ∈ dyadicShell B_s, S x → (1 : ℚ) ≤ w x)
    (h_sum_lt : ∑ x ∈ dyadicShell B_s, w x < 1) :
    rawSurvivorCount B_s S = 0 := by
  have hle : (rawSurvivorCount B_s S : ℚ) ≤ ∑ x ∈ dyadicShell B_s, w x :=
    rawSurvivorCount_le_weight_sum B_s S w h_w_nonneg h_w_surv
  have hlt : (rawSurvivorCount B_s S : ℚ) < 1 := lt_of_le_of_lt hle h_sum_lt
  have hnat : rawSurvivorCount B_s S < 1 := by exact_mod_cast hlt
  omega

theorem beale_collatz_zero_base_floor_closure
    (w : ℕ → ℕ → ℚ) (E_diag E_cross : ℕ → ℚ)
    (h_w_nonneg : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, 0 ≤ w B_s x)
    (h_w_surv : ∀ B_s : ℕ, 2 ≤ B_s → ∀ x ∈ dyadicShell B_s, oddGhostSurvives x → (1 : ℚ) ≤ w B_s x)
    (h_err_bound : ∀ B_s : ℕ, 2 ≤ B_s → |(∑ x ∈ dyadicShell B_s, w B_s x) - (286 : ℚ) / 10 ^ 13| ≤ (240 : ℚ) / 2401 + 1 / 2000 + |E_diag B_s + E_cross B_s|)
    (h_diag : ∀ B_s : ℕ, 2 ≤ B_s → |E_diag B_s| ≤ 840 / 1000)
    (h_cross : ∀ B_s : ℕ, 2 ≤ B_s → |E_cross B_s| ≤ 58 / 1000) :
    GlobalConvergenceStatement := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, rfl⟩
    · have hn2 : 2 ≤ n := by omega
      by_cases heven : n % 2 = 0
      · obtain ⟨k, hk⟩ := ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
        have hstep1 : TrustedCore.collatzIter 1 n = n / 2 := by
          unfold TrustedCore.collatzIter TrustedCore.collatz
          simp [heven]; rfl
        exact ⟨k + 1, by rw [trusted_collatzIter_add, hstep1, hk]⟩
      · have hodd : n % 2 = 1 := by omega
        have hlog1 : 1 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr (by simpa using hn2)
        have hB : 2 ≤ Nat.log2 n + 1 := by omega
        have hmem : n ∈ dyadicShell (Nat.log2 n + 1) := by
          unfold dyadicShell
          simp only [Nat.add_sub_cancel]
          exact Finset.mem_Ico.mpr ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩
        have h_lt_one : ∑ x ∈ dyadicShell (Nat.log2 n + 1), w (Nat.log2 n + 1) x < 1 := by
          have he := (abs_le.mp (h_err_bound (Nat.log2 n + 1) hB)).2
          have htri := abs_add_le (E_diag (Nat.log2 n + 1)) (E_cross (Nat.log2 n + 1))
          have hd := h_diag (Nat.log2 n + 1) hB
          have hc := h_cross (Nat.log2 n + 1) hB
          have hnum : (286 : ℚ) / 10 ^ 13 + (240 : ℚ) / 2401 + 1 / 2000 + 840 / 1000 + 58 / 1000 < 1 := by norm_num
          linarith
        have hzero := rawSurvivorCount_eq_zero_of_lt_one (Nat.log2 n + 1) oddGhostSurvives (w (Nat.log2 n + 1)) (h_w_nonneg _ hB) (h_w_surv _ hB) h_lt_one
        have hng : ¬ ghostSurvives n := fun hg =>
          not_survives_of_rawSurvivorCount_eq_zero (Nat.log2 n + 1) n oddGhostSurvives hmem hzero ⟨Nat.odd_iff.mpr hodd, hg⟩
        unfold ghostSurvives at hng
        push_neg at hng
        obtain ⟨S, hlt⟩ := hng
        have hn_odd : Odd n := Nat.odd_iff.mpr hodd
        have hm_odd : Odd (TrustedCore.syracuseIter S n) := odd_syracuseIter S n hn_odd
        have hmpos : 1 ≤ TrustedCore.syracuseIter S n := by rcases hm_odd with ⟨q, hq⟩; omega
        have hj : TrustedCore.collatzIter (S + cumNu2 n S) n = TrustedCore.syracuseIter S n :=
          (syracuseIter_eq_collatzIter S n hn_odd).symm
        obtain ⟨k, hk⟩ := ih (TrustedCore.syracuseIter S n) hlt hmpos
        exact ⟨k + (S + cumNu2 n S), by rw [trusted_collatzIter_add, hj, hk]⟩

end BealeCollatz.ZeroBaseFloorClosure