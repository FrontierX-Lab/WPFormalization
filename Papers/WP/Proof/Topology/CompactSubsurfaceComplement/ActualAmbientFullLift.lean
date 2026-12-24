import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ConnectedFullLift
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.PeriodicExteriorStabilizer

/-! The actual full lift of the original regular compact subsurface is a
regular closed path-connected region of the ambient upper half-plane,
with literal lifted frontier in the interior of the convex domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups
universe u

namespace WP.V5.Stage1.SupportRelativeCandidate

/-- The interior of a subspace region already contained in the carrier's
ambient interior has the same literal interior after inclusion. -/
theorem interior_image_of_interior_carrier {X : Type u} [TopologicalSpace X]
    {K : Set X} (U : Set K) (hSub : U ⊆ Subtype.val ⁻¹' interior K) :
    interior ((Subtype.val : K → X) '' U) = Subtype.val '' interior U := by
  let i : K → X := Subtype.val
  apply le_antisymm
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := interior_subset hx
    have hOp : IsOpen (i ⁻¹' interior (i '' U)) := isOpen_interior.preimage continuous_subtype_val
    have hS : i ⁻¹' interior (i '' U) ⊆ U := by
      intro q hq
      obtain ⟨q',hq',he⟩ := interior_subset hq
      exact (Subtype.val_injective he) ▸ hq'
    exact mem_image_of_mem i (interior_maximal hS hOp hx)
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨V,hV,hEq⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp
      (isOpen_interior : IsOpen (interior U))
    have hOV : IsOpen (V ∩ interior K) := hV.inter isOpen_interior
    have hS : V ∩ interior K ⊆ i '' U := by
      rintro x ⟨hx,hxK⟩
      let q : K := ⟨x,interior_subset hxK⟩
      have hq : q ∈ interior U := hEq ▸ (show q ∈ i ⁻¹' V from hx)
      exact ⟨q,interior_subset hq,rfl⟩
    refine interior_maximal hS hOV ⟨?_,hSub (interior_subset hp)⟩
    have h : p ∈ (Subtype.val : K → X) ⁻¹' V := hEq.symm ▸ hp
    exact h

/-- Regular closedness of a region contained in the ambient interior of a
closed carrier is preserved by the literal subtype inclusion. -/
theorem regular_closed_image_of_closed_carrier {X : Type u} [TopologicalSpace X]
    {K : Set X} (hK : IsClosed K) (U : Set K)
    (hU : closure (interior U) = U)
    (hSub : U ⊆ Subtype.val ⁻¹' interior K) :
    closure (interior ((Subtype.val : K → X) '' U)) = Subtype.val '' U := by
  rw [interior_image_of_interior_carrier U hSub,hK.isClosedEmbedding_subtypeVal.closure_image_eq,hU]

/-- The ambient frontier of the interior-carried subspace is precisely the
literal image of its original relative frontier. -/
theorem frontier_image_of_closed_interior_carrier {X : Type u} [TopologicalSpace X]
    {K : Set X} (hK : IsClosed K) (U : Set K)
    (hSub : U ⊆ Subtype.val ⁻¹' interior K) :
    frontier ((Subtype.val : K → X) '' U) = Subtype.val '' frontier U := by
  rw [frontier,hK.isClosedEmbedding_subtypeVal.closure_image_eq,
    interior_image_of_interior_carrier U hSub,←image_sdiff Subtype.val_injective,frontier]

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.SubsurfaceCandidate

/-- The full lift is the same subset whether formed in the restricted
convex cover or in the ambient hyperbolic plane. Its regularity, path
connectedness and ambient interior are all verified on that actual set. -/
theorem actual_subsurface_ambient_full_lift
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (hU : closure (interior U) = U)
    (hIn : U ⊆ surfaceInterior Γ C) (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(U,Space Γ C)) x)) :
    let W := OrbitSurface.projection Γ ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
    closure (interior W) = W ∧ IsPathConnected W ∧ W ⊆ interior C := by
  dsimp only
  let K := imageDomain Γ C
  let U₀ := (Subtype.val : Space Γ C → OrbitSurface Γ) '' U
  let W := OrbitSurface.projection Γ ⁻¹' U₀
  have hK : IsClosed K := by
    apply ((isQuotientMap_iff_isClosed.mp
      (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap).2 K).mpr
    rw [preimage_imageDomain Γ C hInv]
    exact hClosed
  have hU₀ : closure (interior U₀) = U₀ := regular_closed_image_of_closed_carrier hK U hU hIn
  have hCC : IsPathConnected (restrictedProjection Γ C ⁻¹' U) :=
    actual_subsurface_full_lift_pathConnected Γ C hInv hConv U x hπ
  have hEq : W = (Subtype.val : C → ℍ) '' (restrictedProjection Γ C ⁻¹' U) := by
    ext w
    constructor
    · rintro ⟨p,hp,he⟩
      have hc : w ∈ C := by
        have hh : OrbitSurface.projection Γ w ∈ imageDomain Γ C := he ▸ p.property
        have hmem : w ∈ OrbitSurface.projection Γ ⁻¹' imageDomain Γ C := hh
        rwa [preimage_imageDomain Γ C hInv] at hmem
      refine ⟨⟨w,hc⟩,?_,rfl⟩
      have hpEq : p = restrictedProjection Γ C ⟨w,hc⟩ := Subtype.ext he
      change restrictedProjection Γ C ⟨w,hc⟩ ∈ U
      rwa [←hpEq]
    · rintro ⟨w,hw,rfl⟩
      exact ⟨restrictedProjection Γ C w,hw,rfl⟩
  have hpOpen := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hpCont := OrbitSurface.continuous_projection Γ
  refine ⟨?_,?_,?_⟩
  · change closure (interior (OrbitSurface.projection Γ ⁻¹' U₀)) = OrbitSurface.projection Γ ⁻¹' U₀
    rw [←hpOpen.preimage_interior_eq_interior_preimage hpCont,
      ←hpOpen.preimage_closure_eq_closure_preimage hpCont,hU₀]
  · change IsPathConnected W
    rw [hEq]
    exact hCC.image' continuous_subtype_val.continuousOn
  · rintro w ⟨p,hp,he⟩
    have hh : OrbitSurface.projection Γ w ∈ interior (imageDomain Γ C) := he ▸ hIn hp
    have hh' : w ∈ OrbitSurface.projection Γ ⁻¹' interior (imageDomain Γ C) := hh
    rwa [preimage_interior Γ C hInv] at hh'

/-- A nonempty region of the original upper half-plane invariant under a
noncyclic free discrete deck group cannot be compact. -/
theorem actual_invariant_nonempty_not_isCompact (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hNC : ¬ IsCyclic Γ)
    (W : Set ℍ) (hInv : Invariant Γ W) (hW : W.Nonempty) : ¬ IsCompact W := by
  intro hComp
  obtain ⟨z,hz⟩ := hW
  obtain ⟨R,hR⟩ := hComp.isBounded.subset_closedBall z
  have hFin : (univ : Set Γ).Finite := by
    apply (FreeLoops.finite_bounded_deck_displacement Γ z R).subset
    intro g _
    have hMem : g • z ∈ Metric.closedBall z R := hR (hInv g z hz)
    change dist z (g • z) ≤ R
    rw [dist_comm]
    exact hMem
  let : Finite Γ := Set.finite_univ_iff.mp hFin
  have hExists : ∃ g : Γ, g ≠ 1 := by
    by_contra! h
    apply hNC
    let : Subsingleton Γ := ⟨fun x y => (h x).trans (h y).symm⟩
    infer_instance
  obtain ⟨g,hg⟩ := hExists
  exact WP.V5.Stage1.FGCore.actual_deck_has_infinite_order Γ g hg (isOfFinOrder_of_finite g)

end WP.V5.Stage1.SupportRelativeCandidate
