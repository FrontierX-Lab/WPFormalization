import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledAtlasGlue
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.StrictBoundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.LegacyLikelihood
import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.MeasurableCells

/-! The labelled proposal is exactly the countable family of original
strict shape cells, with the counting measure on nonroot permutations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry

/-- The exact original finite shape and its nonroot cusp permutation. -/
abbrev ActualFiniteWPLabelledShape (N : ℕ) :=
  {s : Shape // s.numLeaves = N} × Equiv.Perm (Fin N)

/-- The actual admissible coordinates of one fixed original shape. -/
abbrev ActualFiniteWPStrictShapeCell {N : ℕ} (i : ActualFiniteWPLabelledShape N) :=
  {x : Coordinates i.1.val // StrictAdmissible 0 i.1.val x}

/-- The original angle measure on the strict shape subtype. -/
def actualFiniteWPStrictShapeCellMeasure {N : ℕ} (i : ActualFiniteWPLabelledShape N) :
    Measure (ActualFiniteWPStrictShapeCell i) :=
  (cellMeasure 0 i.1.val).comap Subtype.val

/-- Each strict shape cell records its literal original ordered code and permutation. -/
def actualFiniteWPLabelledShapeCode {N : ℕ} (i : ActualFiniteWPLabelledShape N)
    (x : ActualFiniteWPStrictShapeCell i) : FiniteTree × Equiv.Perm (Fin N) :=
  (⟨i.1.val,x.val⟩,i.2)

theorem measurable_actual_finite_wp_labelled_shape_code {N : ℕ}
    (i : ActualFiniteWPLabelledShape N) :
    Measurable (actualFiniteWPLabelledShapeCode i) :=
  ((WP.V5.BC.measurable_sigma_inclusion i.1.val).comp measurable_subtype_coe).prodMk
    measurable_const

/-- Returning the strict subtype to its angle space recovers the whole original cell. -/
theorem actual_finite_wp_strict_shape_cell_map {N : ℕ} (i : ActualFiniteWPLabelledShape N) :
    (actualFiniteWPStrictShapeCellMeasure i).map Subtype.val = cellMeasure 0 i.1.val := by
  let val : ActualFiniteWPStrictShapeCell i → Coordinates i.1.val := Subtype.val
  have hE : MeasurableEmbedding val := MeasurableEmbedding.subtype_coe
    (CyclicReroot.measurableSet_strictAdmissible i.1.val 0)
  have h := hE.map_comap (cellMeasure 0 i.1.val)
  have hRange : range val = {x | StrictAdmissible 0 i.1.val x} := Subtype.range_coe
  rw [hRange] at h
  change ((cellMeasure 0 i.1.val).comap val).map val = cellMeasure 0 i.1.val
  refine h.trans ?_
  rw [Common.Followup.cellMeasure_eq_strict,
    Measure.restrict_restrict (CyclicReroot.measurableSet_strictAdmissible i.1.val 0),inter_self]

/-- Summing the original strict shape cell measures recovers the
exact frozen labelled counting and angle proposal. -/
theorem actual_finite_wp_labelled_shape_measure_sum (N : ℕ) :
    Measure.sum (fun i : ActualFiniteWPLabelledShape N =>
      (actualFiniteWPStrictShapeCellMeasure i).map (actualFiniteWPLabelledShapeCode i)) =
      labelledCellSum N := by
  classical
  let Q := {s : Shape // s.numLeaves = N}
  let m (s : Q) := (cellMeasure 0 s.val).map (Sigma.mk s.val)
  have hFinite : finiteCellSum N = Measure.sum m := by
    ext X hX
    rw [finiteCellSum,Measure.sum_apply _ hX,Measure.sum_apply _ hX]
    have he := tsum_subtype {s : Shape | s.numLeaves = N}
      (fun s => ((cellMeasure 0 s).map (Sigma.mk s)) X)
    change (∑' s : Q, m s X) = _ at he
    rw [he]
    apply tsum_congr
    intro s
    by_cases hs : s.numLeaves = N <;> simp [hs,Set.indicator]
  rw [labelledCellSum,hFinite,show (Measure.count : Measure (Equiv.Perm (Fin N))) =
    Measure.sum (fun p => Measure.dirac p) from rfl,Measure.prod_sum]
  apply congrArg Measure.sum
  funext i
  let _ : IsFiniteMeasure (m i.1) := ⟨by
    change (Measure.map (Sigma.mk i.1.val) (cellMeasure 0 i.1.val)) univ < ⊤
    rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion i.1.val) MeasurableSet.univ,
      preimage_univ]
    rw [←legacy_cellMeasure]
    exact WP.V5.BC.cellMeasure_univ_lt_top 0 i.1.val⟩
  rw [Measure.prod_dirac]
  change _ = ((cellMeasure 0 i.1.val).map (Sigma.mk i.1.val)).map (fun x => (x,i.2))
  rw [Measure.map_map measurable_prodMk_right
    (WP.V5.BC.measurable_sigma_inclusion i.1.val)]
  let c (x : Coordinates i.1.val) : FiniteTree × Equiv.Perm (Fin N) := (⟨i.1.val,x⟩,i.2)
  change (actualFiniteWPStrictShapeCellMeasure i).map (c ∘ Subtype.val) =
    (cellMeasure 0 i.1.val).map c
  have hc : Measurable c := (WP.V5.BC.measurable_sigma_inclusion i.1.val).prodMk measurable_const
  rw [←Measure.map_map hc measurable_subtype_coe]
  apply congrArg (Measure.map c)
  exact actual_finite_wp_strict_shape_cell_map i

end WP.V5.Brownian.BC.FiniteForestGeometry
