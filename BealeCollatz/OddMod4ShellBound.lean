import BealeCollatz.ConcreteCRTFilter

namespace BealeCollatz.OddMod4ShellBound

open Classical

open BealeCollatz BealeCollatz.ShellMeasureBridge BealeCollatz.ConcreteCRTFilter

/-- **Mod-4 Survivor Injection (`x ↦ x / 4`)**:
Inside `dyadicShell B_s` (`3 ≤ B_s`), every integer satisfying `concreteCRTSurvivor B_s x`
has `x % 4 = 3`, so the quotient map `x ↦ x / 4` is injective on the filtered survivors
and maps every survivor into `Finset.Ico (2 ^ (B_s - 3)) (2 ^ (B_s - 2))`. -/
theorem rawSurvivorCount_concreteCRT_le_quarter_shell (B_s : ℕ) (hB : 3 ≤ B_s) :
    rawSurvivorCount B_s (concreteCRTSurvivor B_s) ≤ 2 ^ (B_s - 3) := by
  unfold rawSurvivorCount
  have hinj : Set.InjOn (fun x => x / 4)
      ((dyadicShell B_s).filter (fun x => concreteCRTSurvivor B_s x)) := by
    intro x hx y hy hdiv
    have hx4 : x % 4 = 3 := (Finset.mem_filter.mp hx).2.2.1
    have hy4 : y % 4 = 3 := (Finset.mem_filter.mp hy).2.2.1
    omega
  have hsub : ((dyadicShell B_s).filter (fun x => concreteCRTSurvivor B_s x)).image (fun x => x / 4) ⊆
      Finset.Ico (2 ^ (B_s - 3)) (2 ^ (B_s - 2)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    have hx_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    have hpow_lo : 2 ^ (B_s - 1) = 4 * 2 ^ (B_s - 3) := by
      have hexp : B_s - 1 = 2 + (B_s - 3) := by omega
      rw [hexp, pow_add]; norm_num
    have hpow_hi : 2 ^ B_s = 4 * 2 ^ (B_s - 2) := by
      have hexp : B_s = 2 + (B_s - 2) := by omega
      rw [hexp, pow_add]; norm_num
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard_eq := Finset.card_image_of_injOn hinj
  have hcard_le := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard_le
  have hdiff : 2 ^ (B_s - 2) - 2 ^ (B_s - 3) = 2 ^ (B_s - 3) := by
    have hexp : B_s - 2 = (B_s - 3) + 1 := by omega
    rw [hexp, pow_succ]; omega
  have hcard_congr : ((dyadicShell B_s).filter (fun x => concreteCRTSurvivor B_s x)).card =
      (Finset.filter (concreteCRTSurvivor B_s) (dyadicShell B_s)).card := by
    congr 1; ext x; simp
  omega

end BealeCollatz.OddMod4ShellBound