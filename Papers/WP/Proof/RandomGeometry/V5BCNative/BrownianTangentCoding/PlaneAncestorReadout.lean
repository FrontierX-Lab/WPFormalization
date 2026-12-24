import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneAncestorGaussianLabels

/-! Borel last exits at the original ancestor heights of the diverging
two-sided plane lifetime. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

abbrev PlaneSnakeTransientLifetime := {X : PlaneSnakeHolderLifetime //
  Tendsto X.val atBot atTop ∧ Tendsto X.val atTop atTop}

private theorem measurableSet_planeAncestorRight_ge (x : ℝ≥0) (a : ℝ) :
    MeasurableSet {X : PlaneSnakeTransientLifetime | a ≤ planeAncestorRight X.val.val x} := by
  by_cases ha : a ≤ 0
  · have hEq : {X : PlaneSnakeTransientLifetime | a ≤ planeAncestorRight X.val.val x} = univ := by
      ext X
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ha.trans (planeAncestorCut_spec X.val.val X.val.property.2.1 X.property.1 X.property.2 x.property).2.1
    rw [hEq]
    exact MeasurableSet.univ
  let F (n : ℕ) : Set (PlaneSnakeTransientLifetime × Icc a (n : ℝ)) :=
    {p | p.1.val.val p.2 ≤ (x : ℝ)}
  have hEq : {X : PlaneSnakeTransientLifetime | a ≤ planeAncestorRight X.val.val x} =
      ⋃ n, Prod.fst '' F n := by
    ext X
    constructor
    · intro hX
      let t := planeAncestorRight X.val.val x
      have hValue : X.val.val t = x :=
        (planeAncestorCut_spec X.val.val X.val.property.2.1 X.property.1 X.property.2 x.property).2.2.2.1
      have hLower : a ≤ t := hX
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.mpr ⟨n, (X, ⟨t, hLower, hn⟩), hValue.le, rfl⟩
    · intro hX
      obtain ⟨n, ⟨Y, t⟩, hLow, hEq⟩ := mem_iUnion.mp hX
      change Y = X at hEq
      subst Y
      change X.val.val t ≤ (x : ℝ) at hLow
      change a ≤ planeAncestorRight X.val.val x
      by_contra! h
      have hAbove := (planeAncestorCut_spec X.val.val X.val.property.2.1 X.property.1 X.property.2 x.property).2.2.2.2
      exact not_le_of_gt (hAbove t (Or.inr (h.trans_le t.property.1))) hLow
  rw [hEq]
  apply MeasurableSet.iUnion
  intro n
  let _ : CompactSpace (Icc a (n : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply IsClosed.measurableSet
  apply isClosedMap_fst_of_compactSpace
  exact isClosed_le (by fun_prop) continuous_const

/-- The running last-exit readout is Borel at each nonnegative ancestor height. -/
theorem measurable_planeAncestorRight (x : ℝ≥0) :
    Measurable (fun X : PlaneSnakeTransientLifetime => planeAncestorRight X.val.val x) := by
  apply measurable_of_Iio
  intro a
  change MeasurableSet {X : PlaneSnakeTransientLifetime | planeAncestorRight X.val.val x < a}
  simpa only [Set.compl_ofPred, not_le] using (measurableSet_planeAncestorRight_ge x a).compl

/-- Joint lifetime–label observations at actual ancestor heights are Borel. -/
theorem measurable_planeAncestorLabel (x : ℝ≥0) :
    Measurable (fun p : PlaneSnakeTransientLifetime × C(ℝ, ℝ) =>
      p.2 (planeAncestorRight p.1.val.val x)) := by
  let read : C(ℝ, ℝ) × ℝ → ℝ := fun q => q.1 q.2
  have hRead : Measurable read := (show Continuous read by fun_prop).measurable
  exact hRead.comp (measurable_snd.prodMk ((measurable_planeAncestorRight x).comp measurable_fst))

end WP.V5.Brownian.TangentCoding
