import Papers.WP.Proof.Geometry.ActualCorePI1.DomainCover
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeExterior
import Mathlib.Topology.Homotopy.Lifting

/-! A compact subsurface whose inclusion surjects on π₁ has a connected
full preimage in the original convex covering domain. The argument uses
literal lift endpoints, so it supplies the covering side of the actual
relative exterior problem without a complement classification premise. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped unitInterval UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.SupportRelativeCandidate

/-- Surjectivity from the actual subspace on based loops allows any two
lifts of its base point to be joined entirely inside its full preimage. -/
theorem joinedIn_cover_fiber_of_pi1_surjective
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [PathConnectedSpace E] {q : E → B} (hCover : IsCoveringMap q)
    {U : Set B} (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U,B)) x))
    {a b : E} (ha : q a = x.val) (hb : q b = x.val) :
    JoinedIn (q ⁻¹' U) a b := by
  let j : C(U,B) := ⟨Subtype.val,continuous_subtype_val⟩
  let p := PathConnectedSpace.somePath a b
  let β : Path x.val x.val := (p.map hCover.continuous).cast ha.symm hb.symm
  obtain ⟨α,hα⟩ := hπ (FundamentalGroup.fromPath (.mk β))
  let ea : q ⁻¹' {x.val} := ⟨a,ha⟩
  let eb : q ⁻¹' {x.val} := ⟨b,hb⟩
  have hMon : hCover.monodromy (FundamentalGroup.toPath (FundamentalGroup.map j x α)) ea = eb := by
    apply hCover.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk p)
    change (Path.Homotopic.Quotient.mk p).map ⟨q,hCover.continuous⟩ =
      (FundamentalGroup.toPath (FundamentalGroup.map j x α)).cast ha hb
    rw [hα]
    simp [β,Path.Homotopic.Quotient.mk_cast]
    rfl
  obtain ⟨ℓ,hℓ⟩ : ∃ ℓ : Path x x, Path.Homotopic.Quotient.mk ℓ = α.toPath := Quotient.exists_rep _
  let L : Path x.val x.val := ℓ.map j.continuous
  have hMon' : hCover.monodromy (.mk L) ea = eb := by
    have he : Path.Homotopic.Quotient.mk L =
        (FundamentalGroup.map j x α).toPath := by
      change (Path.Homotopic.Quotient.mk ℓ).map j = α.toPath.map j
      rw [hℓ]
    rw [he]
    exact hMon
  let Q := hCover.liftPath L a (L.source.trans ha.symm)
  have hEnd : Q 1 = b := congrArg Subtype.val hMon'
  let P : Path a b := ⟨Q,hCover.liftPath_zero _ _ _,hEnd⟩
  refine ⟨P,fun t => ?_⟩
  change q (Q t) ∈ U
  have he := congrFun (hCover.liftPath_lifts L a (L.source.trans ha.symm)) t
  change q (Q t) = (ℓ t).val at he
  rw [he]
  exact (ℓ t).property

/-- A path-connected π₁-surjective subspace has a path-connected full
preimage in every connected cover, with no compactness assumption. -/
theorem cover_full_preimage_pathConnected_of_pi1_surjective
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [PathConnectedSpace E] {q : E → B} (hCover : IsCoveringMap q)
    {U : Set B} [PathConnectedSpace U] (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U,B)) x))
    (a : E) (ha : q a = x.val) : IsPathConnected (q ⁻¹' U) := by
  have haU : a ∈ q ⁻¹' U := by
    change q a ∈ U
    rw [ha]
    exact x.property
  refine ⟨a,haU,?_⟩
  intro b hb
  let p := PathConnectedSpace.somePath (⟨q b,hb⟩ : U) x
  let L : Path (q b) x.val := p.map continuous_subtype_val
  let Q := hCover.liftPath L b L.source
  have hQ (t : I) : q (Q t) = (p t).val :=
    congrFun (hCover.liftPath_lifts L b L.source) t
  let a' := Q 1
  have ha' : q a' = x.val := (hQ 1).trans (congrArg Subtype.val p.target)
  let P : Path b a' := ⟨Q,hCover.liftPath_zero _ _ _,rfl⟩
  have hLift : JoinedIn (q ⁻¹' U) b a' := by
    refine ⟨P,fun t => ?_⟩
    change q (Q t) ∈ U
    rw [hQ]
    exact (p t).property
  exact (joinedIn_cover_fiber_of_pi1_surjective hCover x hπ ha ha').trans hLift.symm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.CorePI1

/-- The full actual upstairs lift of the compact subsurface of the original
relative exterior target is path-connected. -/
theorem actual_subsurface_full_lift_pathConnected
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,Space Γ C)) x)) :
    IsPathConnected (restrictedProjection Γ C ⁻¹' U) := by
  obtain ⟨a,ha⟩ := (restrictedProjection_openQuotient Γ C hInv).surjective x.val
  let := domain_simplyConnected C hConv ⟨a.val,a.property⟩
  let := domainAction Γ C hInv
  exact cover_full_preimage_pathConnected_of_pi1_surjective
    (restrictedProjection_quotientCovering Γ C hInv).isCoveringMap x hπ a ha

end WP.V5.Stage1.SupportRelativeCandidate
