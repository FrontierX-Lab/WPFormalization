import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledDistanceClosure
import Papers.WP.Proof.Geometry.ActualFilledNormal.RootClassKernel

/-! Equality between sampling an original uniform finite area mark and
pushing it through the exact finite cusp filling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw SourceConstruction
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry WP.V5.Stage1

/-- The original finite tree's filled class kernel, using the old-area
mark on its own literal finite quotient. -/
def finiteOldFilledKernel (F : ClassicalFiniteGeometrySource) (t : FiniteTree) : Measure ProperGHP := by
  classical
  exact if h : StrictAdmissible 0 t.1 t.2 then
    groupOldRootFilledLaw (finiteCofiniteGroup F ⟨t,h⟩).val else 0

theorem measurable_finiteOldFilledKernel (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) : Measurable (finiteOldFilledKernel F) := by
  classical
  exact ((measurable_groupOldRootFilledLaw C).comp
    (measurable_subtype_coe.comp (measurable_finiteCofiniteGroup F))).dite
    measurable_const (measurableSet_finiteStrict 0)

theorem fixed_mark_filled_class_law (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    (markMeasure t.val.1).map (fun m => toProperGHP (finiteMarkedFilledPointed F (insertMark t m))) =
      groupOldRootFilledLaw (finiteCofiniteGroup F t).val := by
  let R := (F.realize t).geometry
  let Γ := finiteCofiniteGroup F t
  let p : Mark t.val.1 → OrbitSurface Γ.val :=
    fun m => R.isometry (actualAreaPoint t.val R.regular m)
  have hsamp : Measurable (actualAreaPoint t.val R.regular) :=
    (measurable_from_prod_countable_right
      (fun v => (R.regular.pieces_continuous v).measurable)).comp
        (measurable_actualVertexPoint t.val)
  have hp : Measurable p := R.area_preserving.measurable.comp hsamp
  have hpoint : (markMeasure t.val.1).map p = WP.V5.Local.Representation.areaRootLaw Γ.val := by
    rw [show p=R.isometry ∘ actualAreaPoint t.val R.regular by rfl,
      ←Measure.map_map R.area_preserving.measurable hsamp,
      actual_uniform_area_point, R.areaRoot_pushforward]
    rfl
  let g : OrbitSurface Γ.val → ProperGHP := groupOldRootFilledClass Γ.val
    (CoherentLift.classicalLift (Deck Γ.val) Γ.val.property.2)
  have hg : Measurable g := measurable_groupOldRootFilledClass Γ.val _
  have hread : (fun m => toProperGHP (finiteMarkedFilledPointed F (insertMark t m))) = g ∘ p := by
    funext m
    have hp' : p m = projection Γ.val (developedPoint F (insertMark t m)) :=
      (R.onPieces (indexEquiv t.val m.1) m.2.2)
    rw [Function.comp_apply,hp']
    exact (groupOldRootFilledClass_projection Γ.val _ _).symm
  rw [hread,←Measure.map_map hg hp,hpoint]
  rfl

private theorem measurable_finite_filled_class (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) :
    Measurable (fun q : StrictMarkedCode => toProperGHP (finiteMarkedFilledPointed F q)) := by
  have h := measurable_groupFilledAt_I_of_polygon_reverse (TopologicalSpace.denseSeq ℍ)
    (fun Γ l z w => groupCountablePolygonCost_le_intrinsicEDist Γ l _
      (TopologicalSpace.denseRange_denseSeq ℍ) z w)
  exact measurable_groupFilledAt_of_normalized C h (markedGroup F) (measurable_markedGroup F)
    (finiteMarkedLift F) (developedPoint F) (measurable_developedPoint F)

private def filledClassKernel (F : ClassicalFiniteGeometrySource) (q : MarkedCode) :
    Measure ProperGHP := by
  classical
  exact if h : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2 then
    Measure.dirac (toProperGHP (finiteMarkedFilledPointed F ⟨q,h⟩)) else 0

private theorem measurable_filledClassKernel (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) :
    Measurable (filledClassKernel F) := by
  classical
  exact Measurable.dite
    (Measure.measurable_dirac.comp (measurable_finite_filled_class C F))
    measurable_const measurableSet_strictMarkedCode

private theorem attachMark_filled_class_law (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource)
    (t : FiniteTree) :
    (attachMark t).bind (filledClassKernel F) = finiteOldFilledKernel F t := by
  classical
  have hi : Measurable (fun m : Mark t.1 => (⟨t.1,(t.2,m)⟩ : MarkedCode)) :=
    (WP.V5.BC.measurable_sigma_inclusion t.1).comp (measurable_const.prodMk measurable_id)
  rw [attachMark]
  have he : ((markMeasure t.1).map (fun m => (⟨t.1,(t.2,m)⟩ : MarkedCode))).bind
      (filledClassKernel F) = (markMeasure t.1).bind
        (fun m => filledClassKernel F ⟨t.1,(t.2,m)⟩) := by
    unfold Measure.bind
    rw [Measure.map_map (measurable_filledClassKernel C F) hi]
    rfl
  rw [he]
  by_cases ht : StrictAdmissible 0 t.1 t.2
  · rw [finiteOldFilledKernel,dite_eq_left ht]
    have hk : (fun m : Mark t.1 => filledClassKernel F ⟨t.1,(t.2,m)⟩) =
        fun m => Measure.dirac (toProperGHP (finiteMarkedFilledPointed F (insertMark ⟨t,ht⟩ m))) := by
      funext m
      exact dite_eq_left ht
    have hm : Measurable (fun m : Mark t.1 =>
        toProperGHP (finiteMarkedFilledPointed F (insertMark ⟨t,ht⟩ m))) :=
      (measurable_finite_filled_class C F).comp (measurable_insertMark ⟨t,ht⟩)
    rw [hk,Measure.bind_dirac_eq_map _ hm]
    exact fixed_mark_filled_class_law F ⟨t,ht⟩
  · rw [finiteOldFilledKernel,dite_eq_right ht]
    have hk : (fun m : Mark t.1 => filledClassKernel F ⟨t.1,(t.2,m)⟩) = fun _ => 0 := by
      funext m
      exact dite_eq_right ht
    rw [hk]
    simp [Measure.bind]

theorem finiteFilledClassLaw_eq_bind (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (N : ℕ) (hN : 0 < N) :
    finiteFilledClassLaw F N = (fixedSizeTreeMeasure 0 N).bind (finiteOldFilledKernel F) := by
  have hf := (measurable_finite_filled_class C F)
  have hk := measurable_filledClassKernel C F
  have hMark : finiteFilledClassLaw F N = (markedCodeLaw 0 N).bind (filledClassKernel F) := by
    rw [←strictMarkedLaw_map_val N hN]
    have he : ((strictMarkedLaw N).map (Subtype.val : StrictMarkedCode → MarkedCode)).bind
        (filledClassKernel F) = (strictMarkedLaw N).bind
          (fun q => filledClassKernel F q.val) := by
      unfold Measure.bind
      rw [Measure.map_map hk measurable_subtype_coe]
      rfl
    rw [he]
    have he' : (fun q : StrictMarkedCode => filledClassKernel F q.val) =
        fun q => Measure.dirac (toProperGHP (finiteMarkedFilledPointed F q)) := by
      funext q
      exact dite_eq_left q.property
    rw [he']
    exact (Measure.bind_dirac_eq_map _ hf).symm
  rw [hMark,markedCodeLaw,Measure.bind_bind measurable_attachMark.aemeasurable hk.aemeasurable]
  congr 1
  funext t
  exact attachMark_filled_class_law C F t

end WP.V5.Brownian.BC.WPQStarClassCoupling
