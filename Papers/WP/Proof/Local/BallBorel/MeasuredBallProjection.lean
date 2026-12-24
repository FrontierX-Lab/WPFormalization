import Papers.WP.Proof.Local.BallBorel.FiniteBallNets
import Papers.WP.Proof.Local.Targets.MeasuredQuotientDefinitions

/-! The fixed upstairs ball presents the full original measured quotient ball
through its orbit projection and the original restricted Dirichlet area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane NNReal

namespace WP.V5.Local.BallBorel

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry WP.V5.Stage1.NativeQuotient

/-- Orbit projection on the closed upstairs ball, with target the actual
compact measured ball used in `quotientBall`. -/
def projectClosedBall (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (r : ℝ≥0) :
    closedBall UpperHalfPlane.I (r : ℝ) → (quotientPointed C Γ).closedBall r := by
  let := metricSpaceFromSpecification Γ (C.geometry Γ)
  intro z
  refine ⟨projection Γ z, ?_⟩
  change projection Γ z ∈ closedBall (root Γ) (r : ℝ)
  rw [native_closedBall_eq Γ (C.geometry Γ), native_ambientClosedBall_eq_image]
  exact mem_image_of_mem _ z.property

@[simp] theorem projectClosedBall_root (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (r : ℝ≥0) :
    projectClosedBall C Γ r ⟨UpperHalfPlane.I, mem_closedBall_self r.property⟩ =
      ((quotientPointed C Γ).closedBall r).root := by
  apply Subtype.ext
  rfl

theorem projectClosedBall_surjective (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (r : ℝ≥0) :
    Function.Surjective (projectClosedBall C Γ r) := by
  let := metricSpaceFromSpecification Γ (C.geometry Γ)
  intro x
  have hx := x.property
  change x.val ∈ closedBall (root Γ) (r : ℝ) at hx
  rw [native_closedBall_eq Γ (C.geometry Γ), native_ambientClosedBall_eq_image] at hx
  obtain ⟨z,hz,heq⟩ := hx
  exact ⟨⟨z,hz⟩, Subtype.ext heq⟩

theorem dist_projectClosedBall (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (r : ℝ≥0)
    (x y : closedBall UpperHalfPlane.I (r : ℝ)) :
    dist (projectClosedBall C Γ r x) (projectClosedBall C Γ r y) = orbitDistance Γ x y := by
  let := metricSpaceFromSpecification Γ (C.geometry Γ)
  exact installed_dist_eq Γ (C.geometry Γ) (projection Γ x) (projection Γ y)

theorem dist_projectClosedBall_le (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (r : ℝ≥0)
    (x y : closedBall UpperHalfPlane.I (r : ℝ)) :
    dist (projectClosedBall C Γ r x) (projectClosedBall C Γ r y) ≤ dist x y := by
  rw [dist_projectClosedBall]
  exact infDist_le_dist_of_mem (MulAction.mem_orbit_self (y : ℍ))

theorem measurable_projectClosedBall (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (r : ℝ≥0) :
    Measurable (projectClosedBall C Γ r) :=
  ((measurable_projection Γ).comp measurable_subtype_coe).subtype_mk

/-- The actual measure on the compact quotient ball is the pushforward of
exactly the Dirichlet area on the fixed upstairs ball. -/
theorem map_dirichletBallArea_projectClosedBall (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (r : ℝ≥0) : (dirichletBallArea Γ r).map (projectClosedBall C Γ r) =
      ((quotientPointed C Γ).closedBall r).measure := by
  let := metricSpaceFromSpecification Γ (C.geometry Γ)
  let S := closedBall (root Γ) (r : ℝ)
  let K := closedBall UpperHalfPlane.I (r : ℝ)
  have hSet : S = ambientClosedBall Γ r := native_closedBall_eq Γ (C.geometry Γ) r
  have hS : MeasurableSet S := by
    rw [hSet]
    exact measurableSet_native_ambientClosedBall Γ r
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet
  let f : K → S := projectClosedBall C Γ r
  let v : S → OrbitSurface Γ := Subtype.val
  have hf : Measurable f := measurable_projectClosedBall C Γ r
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe hS
  change (dirichletBallArea Γ r).map f = (area Γ).comap v
  apply hv.map_injective
  have hMapS : ((area Γ).comap v).map v = (area Γ).restrict S :=
    map_comap_subtype_coe hS _
  rw [Measure.map_map hv.measurable hf, hMapS, dirichletBallArea]
  change (((volume : Measure ℍ).restrict (dirichletDomain Γ)).comap (Subtype.val : K → ℍ)).map
      (projection Γ ∘ Subtype.val) = (area Γ).restrict S
  rw [← Measure.map_map (measurable_projection Γ) measurable_subtype_coe, map_comap_subtype_coe hK,
    area, Measure.restrict_map (measurable_projection Γ) hS,
    Measure.restrict_restrict hK, Measure.restrict_restrict (measurable_projection Γ hS),
    hSet, preimage_ambientClosedBall_inter_dirichletDomain]

end WP.V5.Local.BallBorel
