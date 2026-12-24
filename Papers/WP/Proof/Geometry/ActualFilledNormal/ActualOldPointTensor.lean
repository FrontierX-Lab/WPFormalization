import Papers.WP.Proof.Geometry.ActualFilledNormal.OldIsometryTensor
import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasPath
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.FiniteAgreement

/-! On old points the same original old observation and its exact modified
scalar factor realize the tangent tensor in the actual filled atlas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspRelative

section ArbitraryArea
variable (G H : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]

private theorem group_weight_at_original_old_point (p : OrbitSurface G) :
    let z := chartAt ℂ p p
    Real.sqrt (groupPointCoefficient G (oldPoint G p) z) =
      Real.sqrt (groupModifiedOldFactor G p) / z.im := by
  intro z
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hz : 0 < z.im := oldChart_target_im G p z ((chartAt ℂ p).map_source hp)
  have hSource : OrbitSurface.projection G (UpperHalfPlane.ofComplex z) = p := by
    rw [← oldChart_inverse,show z = chartAt ℂ p p from rfl,(chartAt ℂ p).left_inv hp]
  change Real.sqrt (groupModifiedOldFactor G (OrbitSurface.projection G (UpperHalfPlane.ofComplex z)) /
      z.im^2) = _
  rw [hSource,Real.sqrt_div (groupModifiedOldFactor_positive G p).le, Real.sqrt_sq hz.le]

/-- An actual old-observation germ and equality of the exact modified
factors imply the original preferred tensors agree at the filled old point.
Both orientations of the lifted physical isometry are allowed. -/
theorem group_old_point_tangent_of_lift_and_factors
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint H))
    (E : ℍ ≃ᵢ ℍ) (z : ℍ)
    (hLift : (fun w : ℍ => e (oldPoint G (OrbitSurface.projection G w)))
      =ᶠ[𝓝 z] (fun w => oldPoint H (OrbitSurface.projection H (E w))))
    (hFactor : groupModifiedOldFactor G (OrbitSurface.projection G z) =
      groupModifiedOldFactor H (OrbitSurface.projection H (E z))) :
    let x := oldPoint G (OrbitSurface.projection G z)
    DifferentiableAt ℝ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x) ∧
      ∀ v : ℂ,
        Real.sqrt (groupPointCoefficient H (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (groupFilledLocalCoordinateMap G H e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (groupPointCoefficient G x (chartAt ℂ x x)) * ‖v‖ := by
  intro x
  let q := OrbitSurface.projection G z
  let p := OrbitSurface.projection H (E z)
  let y := oldPoint H p
  have hEx : e x = y := hLift.self_of_nhds
  let u := chartAt ℂ q q
  let w := UpperHalfPlane.ofComplex u
  have hq : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  have hu : 0 < u.im := oldChart_target_im G q u ((chartAt ℂ q).map_source hq)
  have huw : (w : ℂ) = u := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hu)
  have hqu : OrbitSurface.projection G w = q := by
    rw [← oldChart_inverse,show u = chartAt ℂ q q from rfl,(chartAt ℂ q).left_inv hq]
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G w z).mp hqu
  obtain ⟨b,hb⟩ := oldChart_projection_deck_germ H p (E z) (mem_chart_source ℂ p)
  let K := (((deckEquiv G) g).val.trans E).trans ((deckEquiv H) b).val
  let f (v : ℂ) : ℍ := g • UpperHalfPlane.ofComplex v
  have hFu : f u = z := hg
  have hfCont : ContinuousAt f u := (continuous_const_smul g).continuousAt.comp
    (UpperHalfPlane.contMDiffAt_ofComplex (n := (1:ℕ)) hu).continuousAt
  have hFt : Tendsto f (𝓝 u) (𝓝 z) := by rwa [← hFu]
  have hT : Tendsto (fun v : ℂ => (E (f v) : ℂ)) (𝓝 u) (𝓝 ((E z : ℍ) : ℂ)) :=
    (UpperHalfPlane.continuous_coe.tendsto _).comp ((E.continuous.tendsto z).comp hFt)
  have hGerm : groupFilledLocalCoordinateMap G H e x =ᶠ[𝓝 u] oldIsometryComplex K := by
    filter_upwards [hFt.eventually hLift,hT.eventually hb] with v hv hBv
    change e (oldPoint G (OrbitSurface.projection G (f v))) =
      oldPoint H (OrbitSurface.projection H (E (f v))) at hv
    rw [show OrbitSurface.projection G (f v) =
      OrbitSurface.projection G (UpperHalfPlane.ofComplex v) from
        OrbitSurface.projection_smul G g _] at hv
    change _ = mobiusComplex (b : SL(2,ℝ)) (E (f v) : ℂ) at hBv
    rw [UpperHalfPlane.ofComplex_apply] at hBv
    change ((chartAt ℂ (e x)) (e ((oldFilledChart G q).symm v))) = _
    rw [hEx,oldFilledChart_symm_apply,oldChart_inverse,hv]
    change oldFilledChart H p (oldPoint H (OrbitSurface.projection H (E (f v)))) = _
    rw [oldFilledChart_oldPoint,hBv]
    change mobiusComplex (b : SL(2,ℝ)) (E (f v) : ℂ) = (K (UpperHalfPlane.ofComplex v) : ℂ)
    simp only [K,mobiusComplex,f,UpperHalfPlane.ofComplex_apply,IsometryEquiv.trans_apply,deckEquiv_apply]
    rfl
  have hCX : (chartAt ℂ x) x = u := oldFilledChart_oldPoint G q q
  have hCY : (chartAt ℂ (e x)) (e x) = (K w : ℂ) := by
    have h := hGerm.self_of_nhds
    change chartAt ℂ (e x) (e ((chartAt ℂ x).symm u)) = _ at h
    rwa [← hCX,(chartAt ℂ x).left_inv (mem_chart_source ℂ x),hCX] at h
  obtain ⟨hDiff,hNorm⟩ := old_isometry_real_tangent K w
  rw [huw] at hDiff hNorm
  refine ⟨hCX.symm ▸ hDiff.congr_of_eventuallyEq hGerm,fun v => ?_⟩
  rw [hCX,hGerm.fderiv_eq]
  have hW₁ := group_weight_at_original_old_point G q
  have hW₂ := group_weight_at_original_old_point H p
  change Real.sqrt (groupPointCoefficient G x u) = Real.sqrt (groupModifiedOldFactor G q) / u.im at hW₁
  change Real.sqrt (groupPointCoefficient H y ((chartAt ℂ p) p)) =
    Real.sqrt (groupModifiedOldFactor H p) / ((chartAt ℂ p) p).im at hW₂
  have hCY' : (chartAt ℂ p) p = (K w : ℂ) := by
    rw [hEx] at hCY
    exact (oldFilledChart_oldPoint H p p).symm.trans hCY
  rw [hCY',UpperHalfPlane.coe_im] at hW₂
  have hYVal : (chartAt ℂ y) y = (K w : ℂ) := by simpa only [hEx] using hCY
  have hEq : groupModifiedOldFactor G q = groupModifiedOldFactor H p := hFactor
  rw [hW₁,show u.im = w.im from (congrArg Complex.im huw).symm, hEx,hYVal,hW₂]
  calc
    _ = Real.sqrt (groupModifiedOldFactor H p) *
        (‖fderiv ℝ (oldIsometryComplex K) u v‖ / (K w).im) := by ring
    _ = _ := by rw [hNorm,hEq]; ring

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance oldTensorFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance oldTensorFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance oldTensorSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance oldTensorSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- An actual old-observation germ and equality of the exact modified
factors imply the original preferred tensors agree at the filled old point.
Both orientations of the lifted physical isometry are allowed. -/
theorem actual_old_point_tangent_of_lift_and_factors
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (E : ℍ ≃ᵢ ℍ) (z : ℍ)
    (hLift : (fun w : ℍ => e (oldPoint C.lift.group (OrbitSurface.projection C.lift.group w)))
      =ᶠ[𝓝 z] (fun w => oldPoint D.lift.group (OrbitSurface.projection D.lift.group (E w))))
    (hFactor : oldModifiedFactor C (OrbitSurface.projection C.lift.group z) =
      oldModifiedFactor D (OrbitSurface.projection D.lift.group (E z))) :
    let x := oldPoint C.lift.group (OrbitSurface.projection C.lift.group z)
    DifferentiableAt ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) ∧
      ∀ v : ℂ,
        Real.sqrt (pointCoefficient D (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (pointCoefficient C x (chartAt ℂ x x)) * ‖v‖ := by
  have hFactor' : groupModifiedOldFactor C.lift.group (OrbitSurface.projection C.lift.group z) =
      groupModifiedOldFactor D.lift.group (OrbitSurface.projection D.lift.group (E z)) := by
    simpa only [groupModifiedOldFactor_eq_oldModifiedFactor] using hFactor
  simpa only [groupPointCoefficient_eq_pointCoefficient,filledLocalCoordinateMap] using
    group_old_point_tangent_of_lift_and_factors C.lift.group D.lift.group e E z hLift hFactor'

end WP.V5.Spectral.ActualFilledNormal
