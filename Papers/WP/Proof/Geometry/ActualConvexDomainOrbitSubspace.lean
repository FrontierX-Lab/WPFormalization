import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface
import Mathlib.Topology.LocalAtTarget

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
attribute [local instance] Classical.propDecidable
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ)

/-- Ordinary invariance of the actual geometric domain, without quotient data. -/
def Invariant : Prop := ∀ (γ : Γ) (z : ℍ), z ∈ C → γ • z ∈ C

def imageDomain : Set (OrbitSurface Γ) := OrbitSurface.projection Γ '' C
abbrev Space : Type := imageDomain Γ C

theorem preimage_imageDomain (hC : Invariant Γ C) :
    OrbitSurface.projection Γ ⁻¹' imageDomain Γ C = C := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp he
    exact hγ ▸ hC γ w hw
  · intro hz
    exact ⟨z, hz, rfl⟩

theorem imageDomain_closed (hC : Invariant Γ C) (hc : IsClosed C) :
    IsClosed (imageDomain Γ C) := by
  rw [← (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.isClosed_preimage,
    preimage_imageDomain Γ C hC]
  exact hc

theorem preimage_interior (hC : Invariant Γ C) :
    OrbitSurface.projection Γ ⁻¹' interior (imageDomain Γ C) = interior C := by
  rw [(OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_interior_eq_interior_preimage
    (OrbitSurface.continuous_projection Γ), preimage_imageDomain Γ C hC]

theorem preimage_frontier (hC : Invariant Γ C) :
    OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) = frontier C := by
  rw [(OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_frontier_eq_frontier_preimage
    (OrbitSurface.continuous_projection Γ), preimage_imageDomain Γ C hC]

def restrictedProjection (z : C) : Space Γ C := ⟨OrbitSurface.projection Γ z, ⟨z, z.property, rfl⟩⟩

@[simp] theorem restrictedProjection_val (z : C) :
    (restrictedProjection Γ C z).val = OrbitSurface.projection Γ z := rfl

theorem continuous_restrictedProjection : Continuous (restrictedProjection Γ C) :=
  ((OrbitSurface.continuous_projection Γ).comp continuous_subtype_val).subtype_mk _

theorem restrictedProjection_surjective : Function.Surjective (restrictedProjection Γ C) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

def saturationHomeomorph (hC : Invariant Γ C) :
    C ≃ₜ ↥(OrbitSurface.projection Γ ⁻¹' imageDomain Γ C) :=
  Homeomorph.setCongr (preimage_imageDomain Γ C hC).symm

theorem restrictedProjection_openQuotient (hC : Invariant Γ C) :
    IsOpenQuotientMap (restrictedProjection Γ C) := by
  have hq := (OrbitSurface.isOpenQuotientMap_projection Γ).restrictPreimage (imageDomain Γ C)
  exact hq.comp (saturationHomeomorph Γ C hC).isOpenQuotientMap

/-- The total interface map uses a default only outside the actual geometric domain. -/
def projection (base : C) (z : ℍ) : Space Γ C :=
  if hz : z ∈ C then restrictedProjection Γ C ⟨z, hz⟩ else restrictedProjection Γ C base

lemma projection_of_mem (base : C) (z : ℍ) (hz : z ∈ C) :
    projection Γ C base z = restrictedProjection Γ C ⟨z, hz⟩ := by
  simp only [projection, dite_eq_left hz]

lemma projection_val_of_mem (base : C) (z : ℍ) (hz : z ∈ C) :
    (projection Γ C base z).val = OrbitSurface.projection Γ z := by
  rw [projection_of_mem Γ C base z hz]
  rfl

theorem continuousOn_projection (base : C) : ContinuousOn (projection Γ C base) C := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_restrictedProjection Γ C).congr (fun z =>
    (projection_of_mem Γ C base z z.property).symm)

variable [DiscreteTopology Γ]
variable [IsCancelSMul Γ ℍ]

lemma projection_dist (base : C) {z w : ℍ} (hz : z ∈ C) (hw : w ∈ C) :
    dist (projection Γ C base z) (projection Γ C base w) =
      sInf (range (fun δ : PrimitiveAxisBridge.DeckGroup Γ => dist z (δ.val w))) := by
  change dist (projection Γ C base z).val (projection Γ C base w).val = _
  rw [projection_val_of_mem Γ C base z hz, projection_val_of_mem Γ C base w hw]
  exact ActualSurface.quotient_distance_deck_image Γ z w

omit [IsCancelSMul Γ ℍ] in
lemma image_restricted_ball (hC : Invariant Γ C) (z : C) (r : ℝ) :
    restrictedProjection Γ C '' ball z r = ball (restrictedProjection Γ C z) r := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (OrbitSurface.dist_projection_le Γ w z).trans_lt hw
  · intro hp
    change dist p.val (OrbitSurface.projection Γ z.val) < r at hp
    obtain ⟨w, hw, he⟩ := p.property
    obtain ⟨γ, hγ⟩ := OrbitSurface.exists_dist_projection_eq Γ z w
    refine ⟨⟨γ • w, hC γ w hw⟩, ?_, Subtype.ext ?_⟩
    · change dist (γ • w) z.val < r
      rw [dist_comm, ← hγ]
      simpa only [mem_ball, Subtype.dist_eq, he, dist_comm] using hp
    · exact (OrbitSurface.projection_smul Γ γ w).trans he

theorem exists_local_projection_isometry (base : C) (z : ℍ) (hz : z ∈ interior C) :
    ∃ r > 0, ball z r ⊆ C ∧
      WP.External.HyperbolicPacking.IsometryOn (projection Γ C base) (ball z r) := by
  obtain ⟨r, hr, hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  obtain ⟨s, hs, hsc⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  refine ⟨min r s, lt_min hr hs, (ball_subset_ball (min_le_right r s)).trans
    (hsc.trans interior_subset), ?_⟩
  intro x hx y hy
  have hxC := hsc ((ball_subset_ball (min_le_right r s)) hx)
  have hyC := hsc ((ball_subset_ball (min_le_right r s)) hy)
  change dist (projection Γ C base x).val (projection Γ C base y).val = _
  rw [projection_val_of_mem Γ C base x (interior_subset hxC),
    projection_val_of_mem Γ C base y (interior_subset hyC)]
  exact hi.dist_eq ⟨x, (ball_subset_ball (min_le_left r s)) hx⟩
    ⟨y, (ball_subset_ball (min_le_left r s)) hy⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
