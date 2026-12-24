import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.UnmarkedCutRootNormalization

/-! The original cut decomposition also factors the whole finite partition
series, retaining its leaf fugacity before the critical normalization. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot Common ComponentPruning ComponentPatch ComponentCuts ComponentOriginal CyclicReroot
open FixedCutProduct TerminalPort CutRootComparison
open WP.V5.Brownian.BC.Geometry

private abbrev halfShapeWeight (u : ℝ≥0∞) (s : Shape) : ℝ≥0∞ :=
  u ^ s.numLeaves * cellMeasure (Real.pi / 2) s univ

/-- The true half-type unnormalized angular partition series, with an
arbitrary nonnegative extended leaf factor. -/
def ordinaryHalfPartition (u : ℝ≥0∞) : ℝ≥0∞ := ∑' s : Shape, halfShapeWeight u s

private def graftIndexEquiv :
    (Σ t : Shape, OrdinaryFiniteGraftIndex t) ≃ OrdinaryFiniteGraftShape where
  toFun a := a.2.val
  invFun a := ⟨a.full, ⟨a, rfl⟩⟩
  left_inv := by rintro ⟨t, a, h⟩; subst t; rfl
  right_inv _ := rfl

private def graftPortEquiv : OrdinaryFiniteGraftShape ≃
    (Σ s : Shape, Σ red : Option (LeafNodeIndex s),
      {t : LeafNodeIndex s → Shape // ∀ i, red = some i → t i = .nil}) where
  toFun a := ⟨a.skeleton, a.red, ⟨a.children, a.redNil⟩⟩
  invFun a := ⟨a.1, a.2.1, a.2.2.val, a.2.2.property⟩
  left_inv := by intro a; cases a; rfl
  right_inv := by rintro ⟨s, r, t, ht⟩; rfl

private theorem ordinaryHalfPartition_eq_sum_graft (u : ℝ≥0∞) :
    ordinaryHalfPartition u = ∑' a : OrdinaryFiniteGraftShape,
      patchAngularVolume ⟨a.skeleton, a.red.map Sum.inr⟩ *
        ∏ i : LeafNodeIndex a.skeleton, halfShapeWeight u (a.children i) := by
  rw [← graftIndexEquiv.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro t
  change u ^ t.numLeaves * cellMeasure (Real.pi / 2) t univ = _
  rw [ordinaryFiniteGraftFibre_sum, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_apply_univ, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  rintro ⟨a, rfl⟩
  rw [ordinaryFiniteGraftFibre_measure, Finset.prod_mul_distrib]
  change u ^ (graftLeafShapes a.skeleton a.children).numLeaves * _ = _
  rw [graftLeafShapes_numLeaves, ← Finset.prod_pow_eq_pow_sum]
  simp only [graftIndexEquiv, Equiv.coe_fn_mk]
  let A : ℝ≥0∞ := ∏ i : LeafNodeIndex a.skeleton, u ^ (a.children i).numLeaves
  let B : ℝ≥0∞ := ∏ i : LeafNodeIndex a.skeleton, cellMeasure (Real.pi / 2) (a.children i) univ
  let C := patchAngularVolume ⟨a.skeleton, a.red.map Sum.inr⟩
  change A * (C * B) = C * (A * B)
  exact mul_left_comm A C B

private theorem halfShapeWeight_nil (u : ℝ≥0∞) : halfShapeWeight u .nil = u := by
  simp only [halfShapeWeight, halfNilAngleCell_univ, BinaryTree.numLeaves, pow_one, mul_one]

open Classical in
private theorem sum_over_graft_children (u : ℝ≥0∞) (s : Shape)
    (red : Option (LeafNodeIndex s)) :
    (∑' t : {t : LeafNodeIndex s → Shape // ∀ i, red = some i → t i = .nil},
      ∏ i : LeafNodeIndex s, halfShapeWeight u (t.val i)) =
        ∏ i : LeafNodeIndex s, (if red = some i then u else ordinaryHalfPartition u) := by
  let f (i : LeafNodeIndex s) (t : Shape) :=
    if red = some i → t = .nil then halfShapeWeight u t else 0
  have hSum : (∑' t : {t : LeafNodeIndex s → Shape // ∀ i, red = some i → t i = .nil},
      ∏ i : LeafNodeIndex s, halfShapeWeight u (t.val i)) =
        ∑' t : LeafNodeIndex s → Shape, ∏ i : LeafNodeIndex s, f i (t i) := by
    let S : Set (LeafNodeIndex s → Shape) := {t | ∀ i, red = some i → t i = .nil}
    let w (t : LeafNodeIndex s → Shape) := ∏ i : LeafNodeIndex s, halfShapeWeight u (t i)
    change (∑' t : S, w t) = _
    rw [tsum_subtype S w]
    apply tsum_congr
    intro t
    simp only [f, Fintype.prod_ite_zero]
    by_cases ht : ∀ i, red = some i → t i = .nil
    · rw [indicator_of_mem (show t ∈ S from ht), ite_eq_left ht]
    · rw [indicator_of_notMem (show t ∉ S from ht), ite_eq_right ht]
  have hOne (i : LeafNodeIndex s) : (∑' t : Shape, f i t) =
      if red = some i then u else ordinaryHalfPartition u := by
    by_cases hi : red = some i
    · rw [ite_eq_left hi, tsum_eq_single (.nil : Shape)]
      · simp [f, hi, halfShapeWeight_nil]
      · intro t ht
        simp [f, hi, ht]
    · rw [ite_eq_right hi]
      simp only [f, hi, false_implies, ite_true, ordinaryHalfPartition]
  rw [hSum, tsum_product_finite]
  simp_rw [hOne]

open Classical in
/-- Every original half-type angular tree contributes exactly once to the
partition series obtained from its actual unmarked root and true children.
A red port contributes exactly one original leaf fugacity. -/
theorem ordinaryHalfPartition_root_series (u : ℝ≥0∞) :
    ordinaryHalfPartition u = ∑' s : Shape, ∑' red : Option (LeafNodeIndex s),
      patchAngularVolume ⟨s, red.map Sum.inr⟩ *
        ∏ i : LeafNodeIndex s, (if red = some i then u else ordinaryHalfPartition u) := by
  conv_lhs => rw [ordinaryHalfPartition_eq_sum_graft]
  rw [← graftPortEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro s
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro red
  change (∑' t : {t : LeafNodeIndex s → Shape // ∀ i, red = some i → t i = .nil},
    patchAngularVolume ⟨s, red.map Sum.inr⟩ *
      ∏ i : LeafNodeIndex s, halfShapeWeight u (t.val i)) = _
  rw [ENNReal.tsum_mul_left, sum_over_graft_children]

end WP.V5.Brownian.BC.OrdinaryOffspring
