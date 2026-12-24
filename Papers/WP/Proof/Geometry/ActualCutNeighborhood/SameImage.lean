import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Components
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.Collision
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageTransporter

/-! A physical exterior embedding belongs to the actual open ambient
component, so a different chosen lift or enclosing cut cannot change it. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.CutNeighborhood

open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion
open scoped UpperHalfPlane MatrixGroups Pointwise

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Transfer the embedding of a literal intrinsic radius across any
same-image cut chambers of the original ambient surface. -/
theorem coreNeighborhood_injective_of_sameImage
    (F E : Finset (Classes.Primitive Δ)) (z w : ℍ)
    (hz : z ∈ cutOpen Δ F) (hw : w ∈ cutOpen Δ E)
    (hImage : ambientComponentImage Δ F z = ambientComponentImage Δ E w) (R : ℝ)
    (hInj : InjOn (ambientMap Δ F z) (coreNeighborhood Δ F z R)) :
    InjOn (ambientMap Δ E w) (coreNeighborhood Δ E w R) := by
  obtain ⟨γ,hγ⟩ := exists_sameImageTransporter Δ E F w z hw hImage.symm
  have hDom := translated_domain Δ E F w z γ hγ
  by_contra hFail
  obtain ⟨δ,x,hδ,hx,hdx⟩ := (not_injOn_iff_deck_collision Δ E w hw R).mp hFail
  have hOut : ((γ * δ * γ⁻¹ : Δ) : SL(2,ℝ)) ∉ pieceGroup Δ F z := by
    intro h
    apply hδ
    have ht : γ * δ * γ⁻¹ ∈ pieceStabilizer Δ F z :=
      (mem_pieceGroup_iff_stabilizes_component Δ F z (γ * δ * γ⁻¹)).mp h
    exact (mem_pieceGroup_iff_stabilizes_component Δ E w δ).mpr
      ((stabilizer_conjugate Δ E F w z γ hγ δ).mp ht)
  have hDist (y : ℍ) : infDist (γ • y) (pieceDomain Δ F z) = infDist y (pieceDomain Δ E w) := by
    rw [← hDom]
    exact infDist_image (OrbitSurface.isometry_action Δ γ)
  have hMove : (γ * δ * γ⁻¹ : Δ) • (γ • x) = γ • (δ • x) := by
    simp only [mul_smul,inv_smul_smul]
  exact (not_injOn_iff_deck_collision Δ F z hz R).mpr
    ⟨γ * δ * γ⁻¹,γ • x,hOut,by rwa [hDist],by rwa [hMove,hDist]⟩ hInj

omit [IsCancelSMul Δ ℍ] in
/-- The image of the literal intrinsic tube has exactly the same ambient
radius around the projected closed core, without an embedding assumption. -/
theorem ambient_coreNeighborhood_eq_metric_radius
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F) (R : ℝ) :
    ambientMap Δ F z '' coreNeighborhood Δ F z R =
      {p | infDist p (OrbitSurface.projection Δ '' pieceDomain Δ F z) < R} := by
  let C := pieceDomain Δ F z
  let π := OrbitSurface.projection Δ
  let Q := pieceGroup Δ F z
  have hC : C.Nonempty := ⟨z,subset_closure (mem_cutComponent Δ F z hz)⟩
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Q q
    have hx := (projection_mem_neighborhood Δ F z hz R x).mp hq
    obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff hC).mp hx
    change infDist (π x) (π '' C) < R
    exact ((infDist_le_dist_of_mem (show π y ∈ π '' C from ⟨y,hy,rfl⟩)).trans (OrbitSurface.dist_projection_le Δ x y)).trans_lt hxy
  · intro hp
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Δ p
    change infDist (π x) (π '' C) < R at hp
    obtain ⟨_,⟨y,hy,rfl⟩,hxy⟩ := (infDist_lt_iff (hC.image π)).mp hp
    obtain ⟨δ,hδ⟩ := OrbitSurface.exists_dist_projection_eq Δ x y
    let v := δ⁻¹ • x
    have hvy : dist v y < R := by
      have h := (OrbitSurface.isometry_action Δ δ).dist_eq v y
      rw [show δ • v = x by simp [v]] at h
      exact h.symm.trans hδ.symm ▸ hxy
    refine ⟨OrbitSurface.projection Q v, (projection_mem_neighborhood Δ F z hz R v).mpr ?_, ?_⟩
    · exact (infDist_le_dist_of_mem hy).trans_lt hvy
    · exact OrbitSurface.projection_smul Δ δ⁻¹ x

end WP.V5.Stage1.CutNeighborhood
