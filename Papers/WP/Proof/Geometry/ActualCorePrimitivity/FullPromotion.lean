import Papers.WP.Proof.Geometry.ActualCorePrimitivity.Membership
import Papers.WP.Proof.Geometry.ActualCorePrimitivity.InteriorPromotion
import Papers.WP.Proof.Geometry.ActualCarrierNative.Core
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.BoundaryPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open Axial Axial.PrimitiveRoots ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local instance : IsCancelSMul (CarrierNative.inheritedLift B hc l s z hz).group ℍ :=
  CarrierNative.inheritedLift_free B hc l s z hz

/-- Every genuine native primitive axis in the true monodromy core is an
original ambient primitive with its literal physical axis and period. Both
the interior and the boundary alternatives are proved. -/
def promoteCoreAxis
    (o : ℍ) (ho : o ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ)
    (hRange : range u.axis ⊆ CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) :
    PrimitiveAxis (DeckGroup l.group) univ := by
  let C := CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
  let Γ := (CarrierNative.inheritedLift B hc l s z hz).group
  let g : Γ := (deckEquiv Γ).symm u.deck
  let gΔ : l.group := Subgroup.inclusion (CarrierNative.inheritedLift_group_le B hc l s z hz) g
  have hd : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have htrans (t : ℝ) : (gΔ : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    have hh := u.translates t
    rw [hd, deckEquiv_apply] at hh
    exact hh
  refine { deck := deckEquiv l.group gΔ
           axis := u.axis
           isometry := u.isometry
           period := u.period
           period_pos := u.period_pos
           translates := fun t => by rw [deckEquiv_apply]; exact htrans t
           in_domain := fun _ => mem_univ _
           primitive := ?_ }
  intro δ m hm he
  let η : l.group := (deckEquiv l.group).symm δ
  have hroot : η ^ m = gΔ := by
    have hh := congrArg (deckEquiv l.group).symm he
    simpa only [map_pow, MulEquiv.symm_apply_apply] using hh
  have hcomm : Commute η gΔ := by rw [← hroot]; exact Commute.self_pow η m
  obtain ⟨q, hq⟩ := exists_shift_of_commute l.group gΔ η u.axis u.isometry u.period
    u.period_pos htrans hcomm
  have hηK : η ∈ CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz := by
    rcases FiniteCut.isometric_axis_interior_or_frontier C (CoreCover.coreDomain_closed _)
      (CoreCover.coreDomain_convex _) u.axis u.isometry hRange with hI | hF
    · have hηI : η • u.axis 0 ∈ interior C := by
        change (η : SL(2, ℝ)) • u.axis 0 ∈ _
        rw [hq]
        exact hI (mem_range_self _)
      exact CorePrimitive.deck_mem_of_core_interior_overlap B hc l s z hz η (u.axis 0)
        (hI (mem_range_self 0)) hηI
    · have hg := representedAxis_hyperbolic Γ u g hd
      let P := Axial.Classification.conjugator g hg
      have hru : range u.axis = range (conjugateAxis P) := representedAxis_range_eq Γ u g hg hd
      let i : BoundaryWall C := ⟨range u.axis, P, hru.symm, hF⟩
      apply deck_mem_of_core_wall_preservation B hc l s z hz o ho i η
      rintro _ ⟨t, rfl⟩
      change (η : SL(2, ℝ)) • u.axis t ∈ range u.axis
      rw [hq]
      exact mem_range_self _
  have hηΓ : (η : SL(2, ℝ)) ∈ Γ := by
    change (η : SL(2, ℝ)) ∈ (CarrierNative.inheritedLift B hc l s z hz).group
    rw [CarrierNative.inheritedLift_group_eq]
    exact ⟨η, hηK, rfl⟩
  let ηΓ : Γ := ⟨η, hηΓ⟩
  apply u.primitive (deckEquiv Γ ηΓ) m hm
  rw [← map_pow, hd]
  apply congrArg (deckEquiv Γ)
  apply Subtype.ext
  exact congrArg (fun d : l.group => (d : SL(2, ℝ))) hroot

@[simp] theorem promoteCoreAxis_axis
    (o : ℍ) (ho : o ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ)
    (hRange : range u.axis ⊆ CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) :
    (promoteCoreAxis B hc l s z hz o ho u hRange).axis = u.axis := rfl

@[simp] theorem promoteCoreAxis_period
    (o : ℍ) (ho : o ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ)
    (hRange : range u.axis ⊆ CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) :
    (promoteCoreAxis B hc l s z hz o ho u hRange).period = u.period := rfl

/-- The core range condition is itself forced by actual invariance and
convexity. Thus every native primitive is promoted, including boundary
classes, without an axes-in-core or root-closure premise. -/
def promoteNativeAxis
    (o : ℍ) (ho : o ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ) :
    PrimitiveAxis (DeckGroup l.group) univ :=
  promoteCoreAxis B hc l s z hz o ho u
    (primitiveAxis_range_subset _ _ (CarrierNative.core_invariant B hc l s z hz)
      (CoreCover.coreDomain_closed _) (CoreCover.coreDomain_convex _) ⟨o, interior_subset ho⟩ u)

@[simp] theorem promoteNativeAxis_axis
    (o : ℍ) (ho : o ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ) :
    (promoteNativeAxis B hc l s z hz o ho u).axis = u.axis := rfl

@[simp] theorem promoteNativeAxis_period
    (o : ℍ) (ho : o ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ) :
    (promoteNativeAxis B hc l s z hz o ho u).period = u.period := rfl

end WP.V5.Stage1.BoundaryPrimitive
