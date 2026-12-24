import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ParametrizedAngularRotation
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualKleinRibbonSheet
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.VertexRailModel

/-! The complete oriented vertex rails sit in the original covering chart
with exact longitudinal coordinates and original successor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicGaussBonnet

/-- Marked rail data in the single actual chart of an original vertex. -/
structure ActualVertexRailChart {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ))
    (R : NetworkRotation N) (p : OrbitSurface Γ) (angle : DartAt N p → ℝ) where
  n : ℕ
  dart : Fin n ≃ DartAt N p
  center : ℍ
  radius : ℝ
  length : ℝ
  lift : Fin n → ℝ → ℍ
  parameter : Fin n → Icc (0 : ℝ) length ≃ₜ I
  chart : OpenPartialHomeomorph (OrbitSurface Γ) ℂ
  model : VertexRailModel (angle ∘ dart)
  radius_pos : 0 < radius
  radius_le : radius ≤ length
  length_bound (e) : length ≤ (N.finish e - N.start e) / 2
  center_projection : OrbitSurface.projection Γ center = p
  chart_source : chart.source = OrbitSurface.projection Γ '' ball center radius
  chart_target : chart.target = klein '' ball center radius
  chart_eq (z) (hz : z ∈ ball center radius) : chart (OrbitSurface.projection Γ z) = klein z
  lift_isometry (i) : Isometry (lift i)
  lift_zero (i) : lift i 0 = center
  lift_projection (i) (t : ℝ) :
    OrbitSurface.projection Γ (lift i t) =
      N.curve (dart i).val.1 (dartTravel N (dart i).val t)
  ray (i) (t : Icc (0 : ℝ) length) :
    klein (lift i t.val) = klein center +
      ((parameter i t).val * ‖klein (lift i length) - klein center‖) • unitRay (angle (dart i))
  chart_graph : chart '' (N.support ∩ chart.source) =
    (⋃ i, segment ℝ (klein center) (klein (lift i length))) ∩ chart.target
  successor (i) : R.successor (dart i).val = (dart (finRotate n i)).val

/-- Both terminal and ordinary actual vertices carry the full oriented
rail model in their one actual covering chart. -/
theorem exists_actual_vertex_rail_chart {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ))
    (angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ) (h : ∀ p, Injective (angle p))
    (p : OrbitSurface Γ) (hp : p ∈ N.vertices)
    (hAngle : ParametrizedVertexAngles N p (angle p)) :
    Nonempty (ActualVertexRailChart N (networkAngularRotation N angle h) p (angle p)) := by
  obtain ⟨n,order,hOrd,hNext⟩ := exists_sorted_angular_darts N angle h p
  obtain ⟨e,he⟩ := N.vertices_covered p hp
  have hBase : dartStart N (e,false) = p := he
  let i₀ := order.symm ⟨(e,false),hBase⟩
  have hn : 0 < n := i₀.pos
  have hAngle' := hAngle
  obtain ⟨z,r,δ,b,P,hz,hr,hδ,hR,hδe,hπ,hB,hStar,hRay⟩ :=
    actual_parametrized_vertex_ray N p (angle p) hAngle
  obtain ⟨C,hC,hT,hCeq⟩ := exists_original_klein_projection_chart (ball z r) isOpen_ball hπ
  obtain ⟨z',r',δ',b',_,_,_,_,_,_,_,_,hArg⟩ := hAngle'
  let a := angle p ∘ order
  have hWidth (i : Fin n) : a i < a ⟨0,hn⟩ + 2 * Real.pi := by
    change angle p (order i) < angle p (order ⟨0,hn⟩) + 2 * Real.pi
    rw [hArg,hArg]
    linarith only [Complex.arg_le_pi (klein (b' (order i) δ') - klein z'),
      Complex.neg_pi_lt_arg (klein (b' (order ⟨0,hn⟩) δ') - klein z')]
  refine ⟨{
    n := n
    dart := order
    center := z
    radius := r
    length := δ
    lift := b ∘ order
    parameter := P ∘ order
    chart := C
    model := actualVertexRailModel hn a hOrd hWidth
    radius_pos := hr
    radius_le := hR
    length_bound := hδe
    center_projection := hz
    chart_source := hC
    chart_target := hT
    chart_eq := hCeq
    lift_isometry := fun i => (hB (order i)).1
    lift_zero := fun i => (hB (order i)).2.1
    lift_projection := fun i => (hB (order i)).2.2
    ray := fun i => hRay (order i)
    chart_graph := ?_
    successor := hNext
  }⟩
  have hUnion : (⋃ i, segment ℝ (klein z) (klein ((b ∘ order) i δ))) =
      ⋃ d, segment ℝ (klein z) (klein (b d δ)) :=
    order.surjective.iUnion_comp (fun d : DartAt N p => segment ℝ (klein z) (klein (b d δ)))
  rw [hUnion,hT,←hStar]
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    rw [hC] at hy'
    obtain ⟨w,hw,rfl⟩ := hy'
    exact ⟨w,⟨hy,hw⟩,(hCeq w hw).symm⟩
  · rintro ⟨w,⟨hw,hw'⟩,rfl⟩
    exact ⟨OrbitSurface.projection Γ w,⟨hw,hC.symm ▸ mem_image_of_mem _ hw'⟩,hCeq w hw'⟩

end WP.V5.Stage1.GeodesicNeighborhood
