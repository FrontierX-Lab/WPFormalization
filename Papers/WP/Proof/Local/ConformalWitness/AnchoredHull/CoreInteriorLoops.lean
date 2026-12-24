import Papers.WP.Proof.Geometry.ActualCorePI1.HomotopyMaps
import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Presentation
import Papers.WP.Proof.Geometry.ActualReflectionWordPingPong

/-! The genuine interior inclusion preserves the full based fundamental
group of the corresponding geodesically convex quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.CorePI1 WP.V5.Stage1.IntrinsicCompletion

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C₀ : Set ℍ)

def coreInteriorInclusion : C(Space Γ (interior C₀),Space Γ C₀) :=
  ⟨fun q => ⟨q.val,image_mono interior_subset q.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The actual interior and the actual geodesic core carry identical
based classes, via their physical inclusions into the same complete quotient. -/
theorem actual_core_interior_pi1_bijective
    (hInv : Invariant Γ C₀) (hConv : GeodesicallyConvex C₀)
    (x : Space Γ (interior C₀)) :
    Function.Bijective (FundamentalGroup.map (coreInteriorInclusion Γ C₀) x) := by
  obtain ⟨z,rfl⟩ := restrictedProjection_surjective Γ (interior C₀) x
  let q := restrictedProjection Γ (interior C₀) z
  let v : C₀ := ⟨z.val,interior_subset z.property⟩
  let j := coreInteriorInclusion Γ C₀
  let i := orbitInclusion Γ C₀
  have hInt := orbitInclusion_pi1_bijective Γ (interior C₀)
    (invariant_interior_smul Γ C₀ hInv) (actual_geodesicallyConvex_interior C₀ hConv) z
  have hCore : Function.Bijective (FundamentalGroup.map i (j q)) :=
    orbitInclusion_pi1_bijective Γ C₀ hInv hConv v
  have hComp : i.comp j = orbitInclusion Γ (interior C₀) := rfl
  rw [← hComp,pi1_map_comp] at hInt
  change Function.Bijective (FundamentalGroup.map j q)
  refine ⟨?_, pi1_map_surjective_of_comp j i q hCore.1 ?_⟩
  · intro a b hab
    apply hInt.1
    exact congrArg (FundamentalGroup.map i (j q)) hab
  · rw [pi1_map_comp]
    exact hInt.2


omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The ambient open interior of the actual core is the quotient of
the open upstairs interior on the same subgroup. -/
theorem actual_core_interior_image_eq (hInv : Invariant Γ C₀) :
    imageDomain Γ (interior C₀) = interior (imageDomain Γ C₀) := by
  unfold imageDomain at ⊢
  change OrbitSurface.projection Γ '' interior C₀ = interior (imageDomain Γ C₀)
  rw [← preimage_interior Γ C₀ hInv, Set.image_preimage_eq _ (OrbitSurface.projection_surjective Γ)]

end WP.V5.Local.ConformalWitness.AnchoredHull
