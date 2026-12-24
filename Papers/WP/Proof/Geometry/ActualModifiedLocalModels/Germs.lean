import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.Regions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ModifiedLocalModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.RelativeCollar WP.V5.Spectral.FilledWeightCocycle
open Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Every ACTUAL old point is in a genuine original cap, or its FULL
modified factor has the genuine actual axis formula on a neighborhood,
or the factor is locally exactly one. All collar/cusp supports are the
original complete finite catalogues; no classification field is input. -/
theorem actual_old_factor_local_models (x : ℍ) :
    (∃j : Fin C.atlas.count,oldPoint C.lift.group (OrbitSurface.projection C.lift.group x)∈
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source) ∨
    (∃c∈sourceShortClasses C,∃P:SL(2,ℝ),
      (fun z:ℍ => oldModifiedFactor C (OrbitSurface.projection C.lift.group z)) =ᶠ[𝓝 x]
        frameFactor P (translationLength (classDeck C.lift.group c))) ∨
    ((fun z:ℍ => oldModifiedFactor C (OrbitSurface.projection C.lift.group z)) =ᶠ[𝓝 x]
      (fun _ => (1:ℝ))) := by
  classical
  let q := OrbitSurface.projection C.lift.group x
  by_cases hcap : ∃j : Fin C.atlas.count,oldPoint C.lift.group q∈
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source
  · exact Or.inl hcap
  have hcapN := capFactor_eventually_one_off_stock C q (not_exists.mp hcap)
  have hproj : ContinuousAt (OrbitSurface.projection C.lift.group) x := (OrbitSurface.continuous_projection C.lift.group).continuousAt
  have hcapup : (fun z:ℍ => capFactor C (OrbitSurface.projection C.lift.group z)) =ᶠ[𝓝 x]
      (fun _ => (1:ℝ)) := hproj.eventually hcapN
  by_cases hcol : ∃c∈sourceShortClasses C,q∈RelativeCollar.innerRegion C c
  · obtain ⟨c,hc,hq⟩ := hcol
    obtain ⟨P,hframe⟩ := relativeFactor_upstairs_germ C c
      ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc) x hq
    have hsingle := hproj.eventually (collarFactor_eventually_single C c hc q hq)
    refine Or.inr (Or.inl ⟨c,hc,P,?_⟩)
    filter_upwards [hcapup,hsingle,hframe] with z hcapz hsinglez hframez
    rw [oldModifiedFactor,hcapz,one_mul,hsinglez,hframez]
  · have hnot : ∀c∈sourceShortClasses C,q∉RelativeCollar.innerRegion C c := by
      intro c hc hq
      exact hcol ⟨c,hc,hq⟩
    have hcolup := hproj.eventually (collarFactor_eventually_one_off_inner C q hnot)
    refine Or.inr (Or.inr ?_)
    filter_upwards [hcapup,hcolup] with z hcapz hcolz
    rw [oldModifiedFactor,hcapz,hcolz,mul_one]

/-- The same complete local classification in ORIGINAL preferred old
complex charts. In the unchanged branch the coefficient is literally
1/y² on a neighborhood, not merely its value at the center point. -/
theorem actual_old_weight_local_models (p : OrbitSurface C.lift.group) (z : ℂ)
    (hz : z∈(chartAt ℂ p).target) :
    (∃j : Fin C.atlas.count,oldPoint C.lift.group ((chartAt ℂ p).symm z)∈
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source) ∨
    (∃c∈sourceShortClasses C,∃P:SL(2,ℝ),oldWeight C =ᶠ[𝓝 z]
      (fun w:ℂ => frameFactor P (translationLength (classDeck C.lift.group c))
        (UpperHalfPlane.ofComplex w)/w.im^2)) ∨
    (oldWeight C =ᶠ[𝓝 z] (fun w:ℂ => 1/w.im^2)) := by
  have him := oldChart_target_im C.lift.group p z hz
  have hupper : ContinuousAt UpperHalfPlane.ofComplex z :=
    (UpperHalfPlane.contMDiffAt_ofComplex (n:=1) him).continuousAt
  rcases actual_old_factor_local_models C (UpperHalfPlane.ofComplex z) with hcap|hcol|hold
  · refine Or.inl ?_
    rwa [oldChart_inverse C.lift.group p z]
  · obtain ⟨c,hc,P,hN⟩ := hcol
    refine Or.inr (Or.inl ⟨c,hc,P,?_⟩)
    have h := hupper.eventually hN
    filter_upwards [h] with w hw
    rw [oldWeight,hw]
  · refine Or.inr (Or.inr ?_)
    have h := hupper.eventually hold
    filter_upwards [h] with w hw
    rw [oldWeight,hw]
end WP.V5.Spectral.ModifiedLocalModels
