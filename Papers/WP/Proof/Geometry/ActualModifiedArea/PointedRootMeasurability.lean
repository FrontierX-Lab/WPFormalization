import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootObservation
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassPointedFinite
import Papers.WP.Proof.Geometry.ActualFilledNormal.NativeFilledClassBorel
import Papers.WP.Proof.Geometry.ActualFilledNormal.FilledPolygonExact

/-! The old and new finite WP root kernels observe the same filled
metric and area. Both are Borel on the original WP moduli family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

universe u v w

namespace WP.V5.Spectral.ModifiedArea

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.Statements
open WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

local instance approachLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance approachLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) {n : ℕ} (hs : WP.Stable 0 n)

private theorem measurable_sourceGroup :
    Measurable (B.group 0 n hs) :=
  (B.measurableGroup 0 n hs).subtype_mk

/-- The actual filled observation is jointly Borel when an old root
is read from an upstairs representative in the original half-plane. -/
theorem measurable_wp_filled_observation_upstairs (Q : QuotientClassicalGeometry) :
    Measurable (fun p : G.Moduli 0 n (fun _ => 0) × ℍ =>
      let C := (W.typeData 0 n hs).sourceCusps p.1
      let := C.discrete
      let := C.free
      wpFilledProperGHPObservation W hs p.1 (oldPoint C.lift.group
        (WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group p.2))) := by
  let l (Γ : SurfaceGroup) := CoherentLift.classicalLift (Deck Γ) Γ.property.2
  have hNorm := measurable_groupFilledAt_I_of_polygon_reverse (TopologicalSpace.denseSeq ℍ)
    (fun Γ a z y => groupCountablePolygonCost_le_intrinsicEDist Γ a _
      (TopologicalSpace.denseRange_denseSeq ℍ) z y)
  let read (p : SurfaceGroup × ℍ) := toProperGHP (groupFilledAt p.1 (l p.1) p.2)
  have hRead : Measurable read :=
    measurable_groupFilledAt_of_normalized Q hNorm Prod.fst measurable_fst
      (fun p => l p.1) Prod.snd measurable_snd
  have hm := hRead.comp (((measurable_sourceGroup (B := B) hs).comp measurable_fst).prodMk
    (measurable_snd : Measurable (Prod.snd : G.Moduli 0 n (fun _ => 0) × ℍ → ℍ)))
  convert hm using 1
  funext p
  let Γ := B.group 0 n hs p.1
  let C := (W.typeData 0 n hs).sourceCusps p.1
  let := C.discrete
  let := C.free
  let x := oldPoint C.lift.group (WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group p.2)
  change toProperGHP (sourcePointed C x) = toProperGHP (groupFilledAt Γ (l Γ) p.2)
  refine ((ProperZero.proper_quotient_relation_bridges
      (groupPointed C.lift.group x) (sourcePointed C x)).1.mpr
      (groupPointed_finite_measuredIsometry C x)).symm.trans ?_
  exact group_filled_class_eq_of_native_old_class_eq Q Γ Γ C.lift (l Γ) p.2 p.2 rfl

/-- The two finite WP kernels of (N.5), on the same original observation,
are measurable as measure-valued functions on the WP moduli space. -/
theorem measurable_wp_filled_root_kernels (Q : QuotientClassicalGeometry) :
    Measurable (oldFilledRootKernel W hs (wpFilledProperGHPObservation W hs)) ∧
      Measurable (newFilledRootKernel W hs (wpFilledProperGHPObservation W hs)) := by
  let XType := G.Moduli 0 n (fun _ => 0)
  let Γ := B.group 0 n hs
  let C := (W.typeData 0 n hs).sourceCusps
  let L (X : XType) := (C X).lift
  have hΓ : Measurable Γ := measurable_sourceGroup hs
  let read (p : XType × ℍ) : ProperGHP :=
    let := (C p.1).discrete
    let := (C p.1).free
    wpFilledProperGHPObservation W hs p.1 (oldPoint (L p.1).group
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection (L p.1).group p.2))
  have hRead : Measurable read := measurable_wp_filled_observation_upstairs W hs Q
  have hDom : MeasurableSet {p : XType × ℍ | p.2 ∈ dirichletDomain (Γ p.1)} :=
    measurableSet_dirichletDomain_joint.preimage ((hΓ.comp measurable_fst).prodMk measurable_snd)
  refine ⟨?_,?_⟩
  · apply Measure.measurable_of_measurable_coe
    intro s hs'
    let E : Set (XType × ℍ) := (read ⁻¹' s) ∩
      {p : XType × ℍ | p.2 ∈ dirichletDomain (Γ p.1)}
    have hE : MeasurableSet E := (hRead hs').inter hDom
    have h := (measurable_const.indicator hE :
      Measurable (E.indicator (fun _ => (1 : ℝ≥0∞)))).lintegral_prod_right'
        (ν := (volume : Measure ℍ))
    convert h using 1
    funext X
    let := (C X).discrete
    let := (C X).free
    let : MeasurableSpace (FilledWPSphere W hs X) := borel _
    let : BorelSpace (FilledWPSphere W hs X) := ⟨rfl⟩
    let f := wpFilledProperGHPObservation W hs X
    have hf : Measurable f := measurable_wpFilledProperGHPObservation W hs X
    have hOld := (continuous_oldPoint (L X).group).measurable
    have hProj := WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection (L X).group
    change ((oldFilledMeasure (C X)).map f) s = _
    rw [oldFilledMeasure, WP.Geometry.HyperbolicModel.OrbitSurface.area_eq_map_restrict
      (L X).group (dirichletDomain_isFundamental (Γ X) (L X)),
      Measure.map_map hOld hProj,Measure.map_map hf (hOld.comp hProj),
      Measure.map_apply (hf.comp (hOld.comp hProj)) hs',
      Measure.restrict_apply (hf.comp (hOld.comp hProj) hs')]
    change (volume : Measure ℍ) ((fun z => (X,z)) ⁻¹' E) =
      ∫⁻ z, E.indicator (fun _ => (1 : ℝ≥0∞)) (X,z) ∂(volume : Measure ℍ)
    rw [← lintegral_indicator_one (measurable_prodMk_left hE)]
    rfl
  · let d (p : XType × ℍ) : ℝ≥0∞ := groupOldDensity (L p.1).group
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection (L p.1).group p.2)
    have hD : Measurable d :=
      (measurable_groupModifiedOldFactor_family (Γ ∘ Prod.fst)
        (hΓ.comp measurable_fst) (fun p : XType × ℍ => L p.1)
        Prod.snd measurable_snd).ennreal_ofReal
    apply Measure.measurable_of_measurable_coe
    intro s hs'
    let E : Set (XType × ℍ) := (read ⁻¹' s) ∩
      {p : XType × ℍ | p.2 ∈ dirichletDomain (Γ p.1)}
    have hE : MeasurableSet E := (hRead hs').inter hDom
    have h := (hD.indicator hE).lintegral_prod_right' (ν := (volume : Measure ℍ))
    convert h using 1
    funext X
    let := (C X).discrete
    let := (C X).free
    let : MeasurableSpace (FilledWPSphere W hs X) := borel _
    let : BorelSpace (FilledWPSphere W hs X) := ⟨rfl⟩
    let f := wpFilledProperGHPObservation W hs X
    let g := oldPoint (L X).group ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (L X).group
    have hf : Measurable f := measurable_wpFilledProperGHPObservation W hs X
    have hg : Measurable g := (continuous_oldPoint (L X).group).measurable.comp
      (WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection (L X).group)
    have hMap := map_groupUpstairsModifiedArea (Γ X) (L X)
    have hFinite := groupActualWeight_area_eq_filledModified (C X)
    change Measure.map f (areaMeasure (actualWeight (C X))) s = _
    rw [actual_weight_area_eq_modified_measure,←hFinite,←hMap,Measure.map_map hf hg,
      Measure.map_apply (hf.comp hg) hs',groupUpstairsModifiedArea,
      withDensity_apply _ (hf.comp hg hs'),Measure.restrict_restrict (hf.comp hg hs')]
    change (∫⁻ z in ((fun z => (X,z)) ⁻¹' E), d (X,z) ∂(volume : Measure ℍ)) = _
    rw [← lintegral_indicator (measurable_prodMk_left hE)]
    rfl

end WP.V5.Spectral.ModifiedArea
