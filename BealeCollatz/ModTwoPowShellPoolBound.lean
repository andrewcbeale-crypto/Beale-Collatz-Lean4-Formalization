import BealeCollatz.ShellDefs
import BealeCollatz.Block19nGeneralization

namespace BealeCollatz.ModTwoPowShellPoolBound
open Classical
open BealeCollatz.ShellDefs

open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteCRTFilter
open BealeCollatz.Block19nGeneralization

theorem rawSurvivorCount_le_card_rem_mul_two_pow (B_s k : ℕ) [DecidablePred (concreteCRTSurvivor B_s)]
    (_hk : 1 ≤ k) (hB : k + 1 ≤ B_s)
    (S_rem : Finset ℕ)
    (h_rem_cover : ∀ x ∈ dyadicShell B_s, concreteCRTSurvivor B_s x → x % 2 ^ k ∈ S_rem) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ S_rem.card * 2 ^ (B_s - k - 1) := by
  unfold rawSurvivorCount
  let F := Finset.filter (concreteCRTSurvivor B_s) (dyadicShell B_s)
  let Q := Finset.Ico (2 ^ (B_s - k - 1)) (2 ^ (B_s - k))
  have hinj : Set.InjOn (fun x => (x % 2 ^ k, x / 2 ^ k)) F := by
    intro x _ y _ hpair
    dsimp only at hpair
    have hm : x % 2 ^ k = y % 2 ^ k := (Prod.mk.inj hpair).1
    have hq : x / 2 ^ k = y / 2 ^ k := (Prod.mk.inj hpair).2
    rw [← Nat.div_add_mod x (2 ^ k), ← Nat.div_add_mod y (2 ^ k), hm, hq]
  have hsub : F.image (fun x => (x % 2 ^ k, x / 2 ^ k)) ⊆ S_rem ×ˢ Q := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    have hx_shell := hx.1
    have hx_surv := hx.2
    have hx_bounds := Finset.mem_Ico.mp hx_shell
    have hpow_lo : 2 ^ (B_s - 1) = 2 ^ k * 2 ^ (B_s - k - 1) := by
      have hexp : B_s - 1 = k + (B_s - k - 1) := by omega
      rw [hexp, pow_add]
    have hpow_hi : 2 ^ B_s = 2 ^ k * 2 ^ (B_s - k) := by
      have hexp : B_s = k + (B_s - k) := by omega
      conv_lhs => rw [hexp, pow_add]
    exact Finset.mem_product.mpr
      ⟨h_rem_cover x hx_shell hx_surv, Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith [hx_bounds.1, hpow_lo]), (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by nlinarith [hx_bounds.2, hpow_hi])⟩⟩
  have hcard_eq := Finset.card_image_of_injOn hinj
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_product, Nat.card_Ico] at hcard_le
  have hdiff : 2 ^ (B_s - k) - 2 ^ (B_s - k - 1) = 2 ^ (B_s - k - 1) := by
    have hexp : B_s - k = (B_s - k - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hexp, pow_succ]
    omega
  rw [hcard_eq, hdiff] at hcard_le
  exact hcard_le

theorem rawSurvivorCount_le_two_pow_of_card_le_two_pow (B_s k m : ℕ) [DecidablePred (concreteCRTSurvivor B_s)]
    (hk : 1 ≤ k) (_hmk : m ≤ k) (hB : k + 1 ≤ B_s)
    (S_rem : Finset ℕ) (hS_card : S_rem.card ≤ 2 ^ m)
    (h_rem_cover : ∀ x ∈ dyadicShell B_s, concreteCRTSurvivor B_s x → x % 2 ^ k ∈ S_rem) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s + m - k - 1) := by
  have h1 := rawSurvivorCount_le_card_rem_mul_two_pow B_s k hk hB S_rem h_rem_cover
  have h2 : S_rem.card * 2 ^ (B_s - k - 1) ≤ 2 ^ m * 2 ^ (B_s - k - 1) :=
    Nat.mul_le_mul_right _ hS_card
  have h3 : 2 ^ m * 2 ^ (B_s - k - 1) = 2 ^ (B_s + m - k - 1) := by
    have hexp : B_s + m - k - 1 = m + (B_s - k - 1) := by omega
    rw [hexp, pow_add]
  linarith

theorem quarter_shell_corollary (B_s : ℕ) [DecidablePred (concreteCRTSurvivor B_s)] (hB : 3 ≤ B_s) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s - 3) := by
  have h := rawSurvivorCount_le_two_pow_of_card_le_two_pow B_s 2 0 (by norm_num) (by norm_num) hB
    {3} (by simp) (fun x _ hsurv => by simp [hsurv.2.1])
  simpa using h

theorem mod19n_shell_pool_corollary (B_s n : ℕ) [DecidablePred (concreteCRTSurvivor B_s)]
    (hn : 1 ≤ n) (hB : 19 * n + 1 ≤ B_s)
    (S_rem : Finset ℕ) (hS_card : S_rem.card ≤ 2 ^ n)
    (h_rem_cover : ∀ x ∈ dyadicShell B_s, concreteCRTSurvivor B_s x → x % 2 ^ (19 * n) ∈ S_rem) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s - 18 * n - 1) := by
  have h := rawSurvivorCount_le_two_pow_of_card_le_two_pow B_s (19 * n) n
    (by omega) (by omega) hB S_rem hS_card h_rem_cover
  have hexp : B_s + n - 19 * n - 1 = B_s - 18 * n - 1 := by omega
  rwa [hexp] at h

end BealeCollatz.ModTwoPowShellPoolBound
