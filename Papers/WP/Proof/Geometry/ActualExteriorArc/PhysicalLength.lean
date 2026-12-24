import Papers.WP.Proof.Geometry.ActualExteriorArc.Cosets
import Papers.WP.Proof.Geometry.HyperbolicAxis

/-! Physical arc length is genuine metric variation on the SAME actual
quotient. The real parameter length is not a desired new length field. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.ExteriorArc
open Set Metric WP.Geometry.HyperbolicModel
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ]

lemma projected_geodesic_lipschitz (a : ℝ → ℍ) (ha : Isometry a) :
    LipschitzWith 1 (OrbitSurface.projection Δ ∘ a) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one,one_mul,Function.comp_apply]
  exact (OrbitSurface.dist_projection_le Δ (a s) (a t)).trans_eq (ha.dist_eq s t)

lemma projected_geodesic_variation [IsCancelSMul Δ ℍ]
    (a : ℝ → ℍ) (ha : Isometry a) (s t : ℝ) :
    eVariationOn (OrbitSurface.projection Δ ∘ a) (Icc s t)=ENNReal.ofReal (t-s) := by
  apply Axial.eVariationOn_eq_of_local_dist _ (projected_geodesic_lipschitz Δ a ha)
  intro p
  obtain ⟨r,hr,hi⟩ := OrbitSurface.exists_ball_projection_isometry Δ (a p)
  refine ⟨r,hr,?_⟩
  intro q hq w hw
  have haq : a q∈ball (a p) r := by
    rw [Metric.mem_ball,ha.dist_eq]
    exact hq
  have haw : a w∈ball (a p) r := by
    rw [Metric.mem_ball,ha.dist_eq]
    exact hw
  exact (hi.dist_eq (⟨a q,haq⟩ : ball (a p) r) (⟨a w,haw⟩ : ball (a p) r)).trans
    (ha.dist_eq q w)

end WP.V5.Stage1.ExteriorArc
