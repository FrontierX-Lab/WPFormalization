import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualAngularRotation
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualEdgeBands
import Papers.WP.Proof.Geometry.CompactConvexSurfaceBoundaryCharts

/-! The lifted straight star and the edge band are actual charts of the
original orbit space. This transport retains the literal graph support
and the written endpoints in the same chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicGaussBonnet

/-- The original projection and Klein coordinate identify an actual open
covering sheet with its open image in the Euclidean plane. -/
theorem exists_original_klein_projection_chart {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω) :
    ∃ e : OpenPartialHomeomorph (OrbitSurface Γ) ℂ,
      e.source = OrbitSurface.projection Γ '' Ω ∧ e.target = klein '' Ω ∧
      ∀ z ∈ Ω, e (OrbitSurface.projection Γ z) = klein z := by
  let p := OpenPartialHomeomorph.ofContinuousOpen
    (hInj.toPartialEquiv (OrbitSurface.projection Γ) Ω)
    (OrbitSurface.continuous_projection Γ).continuousOn
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap hΩ
  have hOpen : IsOpenMap klein := by
    change IsOpenMap ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  let c := OpenPartialHomeomorph.ofContinuousOpen
    (klein_injective.injOn.toPartialEquiv klein Ω) continuous_klein.continuousOn hOpen hΩ
  let e := p.symm.trans' c (show p.source = c.source from rfl)
  refine ⟨e,rfl,rfl,?_⟩
  intro z hz
  change c (p.symm (OrbitSurface.projection Γ z)) = klein z
  have h := p.left_inv (show z ∈ p.source from hz)
  change p.symm (OrbitSurface.projection Γ z) = z at h
  rw [h]
  rfl

/-- The actual quotient vertex chart carries the original graph germ to
precisely the same finite union of literal straight chords. -/
theorem exists_actual_vertex_ribbon_chart {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (p : OrbitSurface Γ)
    (angle : DartAt N p → ℝ) (hAngle : ActualVertexAngles N p angle) :
    ∃ (e : OpenPartialHomeomorph (OrbitSurface Γ) ℂ) (endpoint : DartAt N p → ℂ),
      p ∈ e.source ∧ (∀ d, endpoint d ≠ e p) ∧
      (∀ d, angle d = Complex.arg (endpoint d - e p)) ∧
      e '' (N.support ∩ e.source) =
        (⋃ d, segment ℝ (e p) (endpoint d)) ∩ e.target := by
  obtain ⟨z,r,endpoint,hz,hr,hInj,hE,hStar,hEval⟩ := hAngle
  let Ω := ball z r
  obtain ⟨e,hSource,hTarget,hSheet⟩ := exists_original_klein_projection_chart Ω isOpen_ball hInj
  have hzΩ : z ∈ Ω := mem_ball_self hr
  have hp : p ∈ e.source := hSource.symm ▸ ⟨z,hzΩ,hz⟩
  have heP : e p = klein z := hz ▸ hSheet z hzΩ
  refine ⟨e,endpoint,hp,fun d => heP.symm ▸ hE d,fun d => heP.symm ▸ hEval d,?_⟩
  rw [heP,hTarget,←hStar]
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    rw [hSource] at hy'
    obtain ⟨w,hw,rfl⟩ := hy'
    exact ⟨w,⟨hy,hw⟩,(hSheet w hw).symm⟩
  · rintro ⟨w,⟨hw,hw'⟩,rfl⟩
    exact ⟨OrbitSurface.projection Γ w,⟨hw,hSource.symm ▸ mem_image_of_mem _ hw'⟩,hSheet w hw'⟩

end WP.V5.Stage1.GeodesicNeighborhood
