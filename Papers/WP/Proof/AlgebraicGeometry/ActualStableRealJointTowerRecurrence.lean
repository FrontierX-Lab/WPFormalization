import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerFifth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerLower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineBridge

/-! Propagation of the two measured boundary discrepancies between consecutive genera. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Descendant WP.Analysis.DifferentialPolynomials

def test (g : ℕ) (d : List ℤ) : Prop :=
  let L := (3 * (g : ℤ) - 3) :: d
  (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) = boundary geometricPsi g L

def gap (g : ℕ) := defect topologicalPsiTheory g [3 * (g : ℤ) - 4,3]

private theorem test_iff (g : ℕ) (hg : 4 ≤ g) (d : List ℤ) (hd : ∀ i ∈ d, 2 ≤ i)
    (hu : defect topologicalPsiTheory g (0 :: (3 * (g : ℤ) - 3) :: d) = gap g)
    (x : ℝ) (hl : boundary geometricPsi g ((3 * (g : ℤ) - 3) :: d) -
      boundary topologicalPsiTheory.psi g ((3 * (g : ℤ) - 3) :: d) = x) :
    test g d ↔ (2 * (g : ℝ) + d.length) * gap g = x := by
  let P := topologicalPsiTheory
  have h := numerical_boundary P g (by omega) ((3 * (g : ℤ) - 3) :: d) (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|ht
    · omega
    exact hd i ht)
  unfold test
  dsimp only
  rw [← hu,defect,← hl,← h,List.length_cons,Nat.cast_add,Nat.cast_one,
    show 2 * (g : ℝ) + (d.length + 1) - 1 = 2 * g + d.length by ring,mul_sub]
  exact (sub_left_inj).symm

theorem recurrence (g : ℕ) (hg : 5 ≤ g) :
    (test g [3] ↔ (2 * (g : ℝ) + 1) * gap g = gap (g-1) / 12) ∧
    (test g [2, 2] ↔ (2 * (g : ℝ) + 2) * gap g = gap (g-1) / 12) := by
  let P := topologicalPsiTheory
  obtain ⟨hu,hv⟩ := upper_pair P g (by omega) (primitive P g (by omega))
  obtain ⟨ha,hb⟩ := lower_pair P g hg
  have hp := primitive P (g-1) (by omega)
  have hc : 3 * ((g-1 : ℕ) : ℤ) - 4 = 3 * (g : ℤ) - 7 := by omega
  rw [hc] at hp
  rw [← hp] at hb
  have he : gap (g-1) = defect P (g-1) [3 * (g : ℤ) - 7,3] := by rw [gap,hc]
  rw [he]
  constructor
  · simpa using test_iff g (by omega) [3] (by norm_num) hu _ ha
  simpa using test_iff g (by omega) [2, 2] (by norm_num) hv _ hb

theorem consecutive (g : ℕ) (hg : 5 ≤ g) (ha : test g [3]) (hb : test g [2, 2]) :
    gap g = 0 ∧ gap (g-1) = 0 := by
  obtain ⟨a,b⟩ := recurrence g hg
  have h := a.mp ha
  have k := b.mp hb
  have hz : gap g = 0 := by linear_combination k - h
  rw [hz,mul_zero] at h
  exact ⟨hz,by linarith only [h]⟩

theorem base :
    (Quartic.test 8 [3] ↔ 9 * gap 4 = -defect topologicalPsiTheory 3 [4,4] / 36) ∧
    (Quartic.test 8 [2, 2] ↔ 10 * gap 4 = -defect topologicalPsiTheory 3 [4,4] / 36) := by
  let P := topologicalPsiTheory
  obtain ⟨hu,hv⟩ := upper_pair P 4 (by decide) (primitive P 4 (by decide))
  obtain ⟨ha,hb⟩ := Quartic.lower_pair P
  have a := test_iff 4 (by decide) [3] (by norm_num) hu _ ha
  have b := test_iff 4 (by decide) [2, 2] (by norm_num) hv _ hb
  norm_num [Quartic.test,test] at a b ⊢
  exact ⟨a,b⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
