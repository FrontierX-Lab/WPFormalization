import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw

/-! The literal one-leaf BC angle cell has one point and mass one. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.Geometry

open Common

/-- The sole original finite angle tree with one nonroot leaf. -/
def actualBCOneLeafTree : FiniteTree := ⟨.nil, fun i => Fin.elim0 i⟩

theorem actualBCOneLeafTree_strict :
    StrictAdmissible 0 actualBCOneLeafTree.1 actualBCOneLeafTree.2 :=
  ⟨le_rfl, Real.pi_pos⟩

theorem actual_finite_cell_one_leaf :
    finiteCellSum 1 = Measure.dirac actualBCOneLeafTree := by
  classical
  ext s hs
  rw [finiteCellSum, Measure.sum_apply _ hs]
  rw [tsum_eq_single (b := BinaryTree.nil)]
  · simp only [BinaryTree.numLeaves, ite_true]
    have h : cellMeasure 0 BinaryTree.nil univ = 1 := by
      rw [cellMeasure, Measure.restrict_apply_univ]
      have hSet : {x : Coordinates BinaryTree.nil | Admissible 0 BinaryTree.nil x} = univ := by
        ext x
        exact iff_true_intro ⟨le_rfl, Real.pi_pos⟩
      rw [hSet]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ)))) univ = 1
      exact Measure.pi_empty_univ _
    have hMap :
        (cellMeasure 0 BinaryTree.nil).map (Sigma.mk BinaryTree.nil) =
          Measure.dirac actualBCOneLeafTree := by
      have hf : (Sigma.mk BinaryTree.nil : Coordinates BinaryTree.nil → FiniteTree) =
          fun _ => actualBCOneLeafTree := by
        funext x
        congr 1
        funext i
        exact Fin.elim0 i
      rw [hf, Measure.map_const, h, one_smul]
    rw [hMap]
  · intro t ht
    cases t with
    | nil => exact (ht rfl).elim
    | node u L R =>
      have hSize : L.numLeaves + R.numLeaves ≠ 1 := by
        have hL := BinaryTree.numLeaves_pos L
        have hR := BinaryTree.numLeaves_pos R
        omega
      simp [hSize]

/-- With the original label correction, the one-leaf law consists of this
single tree and its sole nonroot permutation. -/
theorem actual_labelled_cell_one_leaf :
    labelledChartConstant 1 • labelledCellSum 1 =
      Measure.dirac (actualBCOneLeafTree, (1 : Equiv.Perm (Fin 1))) := by
  have : Subsingleton (Equiv.Perm (Fin 1)) :=
    ⟨fun p q => Equiv.ext fun i => Subsingleton.elim (p i) (q i)⟩
  rw [labelledChartConstant, Nat.sub_self, pow_zero, one_smul,
    labelledCellSum, actual_finite_cell_one_leaf, Subsingleton.count_eq_dirac 1,
    Measure.dirac_prod_dirac]

@[simp] theorem actual_one_leaf_labelMap (j : Fin 3) :
    labelMap 1 1 j = j := by
  fin_cases j <;> decide

end WP.V5.Brownian.BC.Geometry
