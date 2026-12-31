import BealeCollatz.Step38Exit
import BealeCollatz.LowMotifTransfer
import BealeCollatz.ConcreteSurvivorWiring
import BealeCollatz.ShellMeasureBridge

namespace BealeCollatz.ConcreteShellWeight

open BealeCollatz BealeCollatz.TrustedCore
open BealeCollatz.ShellMeasureBridge
open BealeCollatz.ConcreteSurvivorWiring

def passes44StepCeiling (x : ℕ) : Bool :=
  (x % 2 == 1) && ((x - (3 ^ 44 - 1)) * 2 ^ cumNu2 x 44 ≤ 3 ^ 44 * x)

def concreteShellWeight (x : ℕ) : ℚ :=
  if passes44StepCeiling x then 1 else 0

def oddGhostSurvives (x : ℕ) : Prop :=
  Odd x ∧ ghostSurvives x

noncomputable instance : DecidablePred oddGhostSurvives :=
  Classical.decPred _

lemma concreteShellWeight_nonneg (x : ℕ) : 0 ≤ concreteShellWeight x := by
  unfold concreteShellWeight
  split_ifs <;> norm_num

theorem not_oddGhostSurvives_descends (n : ℕ) (hn : 2 ^ 71 ≤ n) (hodd : n % 2 = 1)
    (hnsurv : ¬ oddGhostSurvives n) :
    ∃ m : ℕ, m < n ∧ 1 ≤ m ∧ ∃ j : ℕ, TrustedCore.collatzIter j n = m := by
  have hn_odd : Odd n := Nat.odd_iff.mpr hodd
  have hns : ¬ ghostSurvives n := fun hs => hnsurv ⟨hn_odd, hs⟩
  exact not_ghostSurvives_descends n hn hodd hns

theorem one_le_concreteShellWeight_of_oddGhostSurvives
    (B_s : ℕ) (hB : 72 ≤ B_s) (x : ℕ) (hx : x ∈ dyadicShell B_s)
    (hsurv : oddGhostSurvives x) :
    (1 : ℚ) ≤ concreteShellWeight x := by
  rcases hsurv with ⟨hodd, hghost⟩
  have hx_lo : 2 ^ (B_s - 1) ≤ x := (Finset.mem_Ico.mp hx).1
  have h71 : 2 ^ 71 ≤ 2 ^ (B_s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx71 : 2 ^ 71 ≤ x := le_trans h71 hx_lo
  have hge44 : x ≤ syracuseIter 44 x := by
    by_contra hlt
    push_neg at hlt
    exact hghost ⟨44, hlt⟩
  have h_aff := syracuseIter_affine_le x 44 hodd
  have h_mul_lhs : x * 2 ^ cumNu2 x 44 ≤ syracuseIter 44 x * 2 ^ cumNu2 x 44 :=
    Nat.mul_le_mul_right _ hge44
  have h_sub : (x - (3 ^ 44 - 1)) * 2 ^ cumNu2 x 44 ≤ 3 ^ 44 * x := by
    rw [Nat.sub_mul]
    have h_pos44 : 1 ≤ 3 ^ 44 := by norm_num
    omega
  have hodd_mod : x % 2 = 1 := Nat.odd_iff.mp hodd
  have hpass : passes44StepCeiling x = true := by
    unfold passes44StepCeiling
    simp [hodd_mod]
    exact h_sub
  unfold concreteShellWeight
  rw [if_pos hpass]

end BealeCollatz.ConcreteShellWeight