import BealeCollatz.Block19nGeneralization

namespace BealeCollatz.ModTwoPowShellPoolBound

open Classical
open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteCRTFilter
open BealeCollatz.Block19nGeneralization

/-- **Universal `2^k` Shell-Pool Fiber Theorem (`∀ k ≥ 1`, `∀ B_s ≥ k + 1`, `0 sorry`)**:
For ANY power-of-two modulus `2^k` (`k = 1 → ∞`) and any shell `B_s ≥ k + 1`, if every
`concreteCRTSurvivor` in `dyadicShell B_s` has remainder `x % 2^k ∈ S_rem`, then
`rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ S_rem.card * 2 ^ (B_s - k - 1)`. -/
theorem rawSurvivorCount_le_card_rem_mul_two_pow (B_s k : ℕ) (hk : 1 ≤ k)
    (hB : k + 1 ≤ B_s)
    (S_rem : Finset ℕ)
    (h_rem_cover : ∀ x ∈ dyadicShell B_s, concreteCRTSurvivor B_s x → x % 2 ^ k ∈ S_rem) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ S_rem.card * 2 ^ (B_s - k - 1) := by
  unfold rawSurvivorCount
  let M := 2 ^ k
  let F := (dyadicShell B_s).filter (fun x => concreteCRTSurvivor B_s x)
  let Q := Finset.Ico (2 ^ (B_s - k - 1)) (2 ^ (B_s - k))
  have hinj : Set.InjOn (fun x => (x % M, x / M)) F := by
    intro x _ y _ hpair
    have hm : x % M = y % M := (Prod.mk.inj hpair).1
    have hq : x / M = y / M := (Prod.mk.inj hpair).2
    omega
  have hsub : F.image (fun x => (x % M, x / M)) ⊆ S_rem ×ˢ Q := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    have hx_shell := (Finset.mem_filter.mp hx).1
    have hx_surv := (Finset.mem_filter.mp hx).2
    have hx_bounds := Finset.mem_Ico.mp hx_shell
    have hpow_lo : 2 ^ (B_s - 1) = M * 2 ^ (B_s - k - 1) := by
      have hexp : B_s - 1 = k + (B_s - k - 1) := by omega
      rw [hexp, pow_add]
    have hpow_hi : 2 ^ B_s = M * 2 ^ (B_s - k) := by
      have hexp : B_s = k + (B_s - k) := by omega
      rw [hexp, pow_add]
    exact Finset.mem_product.mpr
      ⟨h_rem_cover x hx_shell hx_surv, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hcard_eq := Finset.card_image_of_injOn hinj
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_product, Nat.card_Ico] at hcard_le
  have hdiff : 2 ^ (B_s - k) - 2 ^ (B_s - k - 1) = 2 ^ (B_s - k - 1) := by
    have hexp : B_s - k = (B_s - k - 1) + 1 := by omega
    rw [hexp, pow_succ]; omega
  rw [hcard_eq, hdiff] at hcard_le
  exact hcard_le

/-- **Universal Power-of-Two Exponential Collapse (`|S_rem| ≤ 2^m`, `0 sorry`)**:
Whenever surviving residues modulo `2^k` are bounded by `2^m` (`m ≤ k`),
`rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s + m - k - 1)`. -/
theorem rawSurvivorCount_le_two_pow_of_card_le_two_pow (B_s k m : ℕ)
    (hk : 1 ≤ k) (hmk : m ≤ k) (hB : k + 1 ≤ B_s)
    (S_rem : Finset ℕ) (hS_card : S_rem.card ≤ 2 ^ m)
    (h_rem_cover : ∀ x ∈ dyadicShell B_s, concreteCRTSurvivor B_s x → x % 2 ^ k ∈ S_rem) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s + m - k - 1) := by
  have h1 := rawSurvivorCount_le_card_rem_mul_two_pow B_s k hk hB S_rem h_rem_cover
  have h2 : S_rem.card * 2 ^ (B_s - k - 1) ≤ 2 ^ m * 2 ^ (B_s - k - 1) :=
    Nat.mul_le_mul_right _ hS_card
  have h3 : 2 ^ m * 2 ^ (B_s - k - 1) = 2 ^ (B_s + m - k - 1) := by
    have hexp : B_s + m - k - 1 = m + (B_s - k - 1) := by omega
    rw [hexp, pow_add]
  omega

/-- **Corollary (`k = 2`, `m = 0`): Quarter-Shell `Mod 4` Bound (`≤ 2^(B_s - 3)`)** -/
theorem quarter_shell_corollary (B_s : ℕ) (hB : 3 ≤ B_s) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s - 3) := by
  have h := rawSurvivorCount_le_two_pow_of_card_le_two_pow B_s 2 0 (by norm_num) (by norm_num) hB
    {3} (by simp) (fun x _ hsurv => by simp [hsurv.2.1])
  simpa using h

/-- **Corollary (`k = 19 * n`, `m = n`, `n = 1 → ∞`): Dynamic `19n` Pool Bound (`≤ 2^(B_s - 18*n - 1)`)** -/
theorem mod19n_shell_pool_corollary (B_s n : ℕ) (hn : 1 ≤ n) (hB : 19 * n + 1 ≤ B_s)
    (S_rem : Finset ℕ) (hS_card : S_rem.card ≤ 2 ^ n)
    (h_rem_cover : ∀ x ∈ dyadicShell B_s, concreteCRTSurvivor B_s x → x % 2 ^ (19 * n) ∈ S_rem) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s - 18 * n - 1) := by
  have h := rawSurvivorCount_le_two_pow_of_card_le_two_pow B_s (19 * n) n
    (by omega) (by omega) hB S_rem hS_card h_rem_cover
  have hexp : B_s + n - 19 * n - 1 = B_s - 18 * n - 1 := by omega
  rwa [hexp] at h

end BealeCollatz.ModTwoPowShellPoolBound