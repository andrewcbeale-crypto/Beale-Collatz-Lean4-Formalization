import BealeCollatz.ConcreteCRTFilter

namespace BealeCollatz.OddMod4ShellBound

open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteCRTFilter

theorem rawSurvivorCount_concreteCRT_le_quarter_shell (B_s : ℕ) [DecidablePred (concreteCRTSurvivor B_s)] (hB : 3 ≤ B_s) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s - 3) := by
  unfold rawSurvivorCount
  have hinj : Set.InjOn (fun x => x / 4)
      (Finset.filter (concreteCRTSurvivor B_s) (dyadicShell B_s)) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    rw [Finset.mem_filter] at hx hy
    have hx4 : x % 4 = 3 := hx.2.2.1
    have hy4 : y % 4 = 3 := hy.2.2.1
    omega
  have hsub : (Finset.filter (concreteCRTSurvivor B_s) (dyadicShell B_s)).image (fun x => x / 4) ⊆
      Finset.Ico (2 ^ (B_s - 3)) (2 ^ (B_s - 2)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    have hx_mem := Finset.mem_Ico.mp hx.1
    have hpow_lo : 2 ^ (B_s - 1) = 4 * 2 ^ (B_s - 3) := by
      have hexp : B_s - 1 = 2 + (B_s - 3) := by omega
      rw [hexp, pow_add]; norm_num
    have hpow_hi : 2 ^ B_s = 4 * 2 ^ (B_s - 2) := by
      have hexp : B_s = 2 + (B_s - 2) := by omega
      rw [hexp, pow_add]; norm_num
    have hx_ge4 : 4 * 2 ^ (B_s - 3) ≤ x := by linarith [hx_bounds.1, hpow_lo]
    have hx_lt4 : x < 4 * 2 ^ (B_s - 2) := by linarith [hx_bounds.2, hpow_hi]
    have hx_ge4 : 4 * 2 ^ (B_s - 3) ≤ x := by linarith [hx_bounds.1, hpow_lo]
    have hx_lt4 : x < 4 * 2 ^ (B_s - 2) := by linarith [hx_bounds.2, hpow_hi]
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard_eq := Finset.card_image_of_injOn hinj
  have hcard_le := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard_le
  have hdiff : 2 ^ (B_s - 2) - 2 ^ (B_s - 3) = 2 ^ (B_s - 3) := by
    have hexp : B_s - 2 = (B_s - 3) + 1 := by omega
    conv_lhs => arg 1; rw [hexp, pow_succ]
    omega
  omega

end BealeCollatz.OddMod4ShellBound