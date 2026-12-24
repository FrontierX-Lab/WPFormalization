import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualProjection
import Papers.WP.Proof.Geometry.ActualUnitCuspProjectionDepthBorel

/-! The original clipping displacement is a scalar of the actual based
PSL surface and is independent of its coherent real lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SurfaceRooting
open WP.V5.Local.BallBorel WP.V5.Local.TupleIntegral WP.V5.Stage1
open WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem original_sphere_unit_cusp_depth_iff_based_short_parabolic
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] [Fintype (ParabolicCuspClass l.group)] (z : ℍ) (u : ℝ) (hu : 0 ≤ u) :
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
    let T := originalSphereUnitCuspProjection l.group
    u < dist (π z) (T (π z)) ↔ (reframedSurface Γ (modelFrame (z,0))).val ∈
      shortParabolicRootEvent (2*Real.arsinh (Real.exp (-u)/2)) := by
  intro π T
  let h := actual_complete_unit_cusp_framed_displacement_tail l.group
  let g := h.choose
  let P := h.choose_spec.choose
  have hSpec := h.choose_spec.choose_spec.choose_spec
  change π z ∈ {x | u < dist x (T x)} ↔ _
  rw [actual_unit_cusp_displacement_superlevel l.group g P T hSpec.2.1 hSpec.2.2.2.1
    hSpec.2.2.2.2.1 hSpec.2.2.2.2.2.1 u hu]
  rw [←show 1/Real.exp (-u) = Real.exp u by simp [Real.exp_neg]]
  rw [actual_cusp_occupation_iff_primitive_short_displacement l.group g P
      hSpec.1 hSpec.2.1 _ (Real.exp_pos _) z,primitive_short_parabolic_iff_short_parabolic]
  exact (reframe_cusp_event_iff_lift_at Γ l (modelFrame (z,0)) z (modelFrame_smul_I (z,0)) _).symm

/-- Every point of the true retained unit core is fixed by the original
unit-cusp projection. -/
theorem original_sphere_unit_cusp_projection_fixes_range
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)]
    (x : WP.Geometry.HyperbolicModel.OrbitSurface Γ)
    (hx : x ∈ range (originalSphereUnitCuspProjection Γ)) :
    originalSphereUnitCuspProjection Γ x = x := by
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
  let h := actual_complete_unit_cusp_framed_displacement_tail Γ
  let P := h.choose_spec.choose
  have hSpec := h.choose_spec.choose_spec.choose_spec
  rw [show range (originalSphereUnitCuspProjection Γ) =
    (⋃ c, π '' ((fun p : ℍ => P c • p) '' horoballStrip 1 1))ᶜ from hSpec.2.2.2.2.2.1] at hx
  exact hSpec.2.2.2.2.1 x (fun c hc => hx (mem_iUnion.mpr ⟨c,hc⟩))

/-- The actual core projection displacement agrees for any two coherent
real lifts of the same discrete original surface group. -/
theorem original_sphere_unit_cusp_depth_eq_of_coherent_lifts
    (Γ : SurfaceGroup) (l m : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [DiscreteTopology m.group]
    [IsCancelSMul l.group ℍ] [IsCancelSMul m.group ℍ] [Fintype (ParabolicCuspClass l.group)]
    [Fintype (ParabolicCuspClass m.group)] (z : ℍ) :
    let p := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z
    let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection m.group z
    dist p (originalSphereUnitCuspProjection l.group p) =
      dist q (originalSphereUnitCuspProjection m.group q) := by
  intro p q
  let a := dist p (originalSphereUnitCuspProjection l.group p)
  let b := dist q (originalSphereUnitCuspProjection m.group q)
  have ht (u : ℝ) (hu : 0 ≤ u) : u < a ↔ u < b :=
    (original_sphere_unit_cusp_depth_iff_based_short_parabolic Γ l z u hu).trans
      (original_sphere_unit_cusp_depth_iff_based_short_parabolic Γ m z u hu).symm
  apply le_antisymm
  · by_contra! hb
    exact (lt_irrefl b) ((ht b dist_nonneg).mp hb)
  · by_contra! ha
    exact (lt_irrefl a) ((ht a dist_nonneg).mpr ha)

end WP.V5.Brownian
