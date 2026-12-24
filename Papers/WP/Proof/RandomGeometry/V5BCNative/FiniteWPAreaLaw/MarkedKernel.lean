import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.Kernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteMarkedBorel.Class

/-! Literal selected vertex/corner/triangle-point sampling gives the SAME
fixed finite surface full-area class law. Zero outside the actual strict
support is a partial readout, not an arbitrarily selected metric space. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Brownian.BC.FiniteWPAreaLaw
open MeasureTheory Set Common FiniteUniformRootMark FiniteMarkedBorel
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry

def markedClassKernel (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (q : MarkedCode) : Measure ProperGHP := by
  classical
  exact if h : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2 then
    Measure.dirac (finiteMarkedClass C F ⟨q,h⟩) else 0

@[fun_prop] theorem measurable_markedClassKernel (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) : Measurable (markedClassKernel C F) := by
  classical
  exact Measurable.dite
    (Measure.measurable_dirac.comp (measurable_finiteMarkedClass C F))
    measurable_const measurableSet_strictMarkedCode

def insertMark (t : StrictFiniteTree 0) (m : Mark t.val.1) : StrictMarkedCode :=
  ⟨⟨t.val.1,(t.val.2,m)⟩,t.property⟩

@[fun_prop] theorem measurable_insertMark (t : StrictFiniteTree 0) : Measurable (insertMark t) := by
  exact ((WP.V5.BC.measurable_sigma_inclusion t.val.1).comp
    (measurable_const.prodMk measurable_id)).subtype_mk

theorem fixed_mark_class_law (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    (markMeasure t.val.1).map (fun m => finiteMarkedClass C F (insertMark t m))=
      surfaceGHPLaw C (finiteCofiniteGroup F t) := by
  let R := (F.realize t).geometry
  let Gamma := finiteCofiniteGroup F t
  let p : Mark t.val.1 → OrbitSurface Gamma.val :=
    fun m => R.isometry (actualAreaPoint t.val R.regular m)
  have hsamp : Measurable (actualAreaPoint t.val R.regular) :=
    (measurable_from_prod_countable_right
      (fun v => (R.regular.pieces_continuous v).measurable)).comp
        (measurable_actualVertexPoint t.val)
  have hp : Measurable p := R.area_preserving.measurable.comp hsamp
  have hpoint : (markMeasure t.val.1).map p=WP.V5.Local.Representation.areaRootLaw Gamma.val := by
    rw [show p=R.isometry ∘ actualAreaPoint t.val R.regular by rfl,
      ←Measure.map_map R.area_preserving.measurable hsamp,
      actual_uniform_area_point, R.areaRoot_pushforward]
    rfl
  let g : OrbitSurface Gamma.val → ProperGHP := fun y => toProperGHP (quotientPointedAt C Gamma.val y)
  have hg : Measurable g := measurable_quotientClassAt C Gamma.val
  have hread : (fun m => finiteMarkedClass C F (insertMark t m))=g ∘ p := by
    funext m
    unfold finiteMarkedClass g p
    congr 2
    exact (R.onPieces (indexEquiv t.val m.1) m.2.2).symm
  rw [hread,←Measure.map_map hg hp,hpoint]
  exact (surfaceGHPLaw_eq_areaRoot C Gamma).symm

theorem attachMark_class_law (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (t : FiniteTree) :
    (attachMark t).bind (markedClassKernel C F)=finiteKernel C F t := by
  classical
  have hi : Measurable (fun m : Mark t.1 => (⟨t.1,(t.2,m)⟩ : MarkedCode)) :=
    (WP.V5.BC.measurable_sigma_inclusion t.1).comp (measurable_const.prodMk measurable_id)
  rw [attachMark]
  have he : ((markMeasure t.1).map (fun m => (⟨t.1,(t.2,m)⟩ : MarkedCode))).bind
      (markedClassKernel C F) = (markMeasure t.1).bind
        (fun m => markedClassKernel C F ⟨t.1,(t.2,m)⟩) := by
    unfold Measure.bind
    rw [Measure.map_map (measurable_markedClassKernel C F) hi]
    rfl
  rw [he]
  by_cases ht : StrictAdmissible 0 t.1 t.2
  · rw [finiteKernel,dite_eq_left ht]
    have hk : (fun m : Mark t.1 => markedClassKernel C F ⟨t.1,(t.2,m)⟩)=
        fun m => Measure.dirac (finiteMarkedClass C F (insertMark ⟨t,ht⟩ m)) := by
      funext m
      exact dite_eq_left ht
    rw [hk]
    have hm : Measurable (fun m => finiteMarkedClass C F (insertMark ⟨t,ht⟩ m)) :=
      (measurable_finiteMarkedClass C F).comp (measurable_insertMark ⟨t,ht⟩)
    rw [Measure.bind_dirac_eq_map _ hm]
    exact fixed_mark_class_law C F ⟨t,ht⟩
  · rw [finiteKernel,dite_eq_right ht]
    have hk : (fun m : Mark t.1 => markedClassKernel C F ⟨t.1,(t.2,m)⟩)=fun _ => 0 := by
      funext m
      exact dite_eq_right ht
    rw [hk]
    simp [Measure.bind]

end WP.V5.Brownian.BC.FiniteWPAreaLaw
