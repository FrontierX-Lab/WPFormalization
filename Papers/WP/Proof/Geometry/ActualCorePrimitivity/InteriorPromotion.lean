import Papers.WP.Proof.Geometry.ActualCorePrimitivity.InteriorOverlap
import Papers.WP.Proof.Geometry.ActualCarrierNative.Lift

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CorePrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open Axial Axial.PrimitiveRoots

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local instance : IsCancelSMul (CarrierNative.inheritedLift B hc l s z hz).group ℍ :=
  CarrierNative.inheritedLift_free B hc l s z hz

/-- An actual native primitive whose WHOLE physical axis lies in the core
interior is primitive in the ORIGINAL ambient group. Every alleged ambient
root preserves that exact axis, hence belongs to true monodromy by the
PROVED interior-overlap criterion. No root-closure premise is supplied. -/
def promoteInteriorCoreAxis
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ)
    (hI : range u.axis ⊆ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) :
    PrimitiveAxis (DeckGroup l.group) univ := by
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
  have hηI : η • u.axis 0 ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) := by
    change (η : SL(2, ℝ)) • u.axis 0 ∈ _
    rw [hq]
    exact hI (mem_range_self _)
  have hηK := deck_mem_of_core_interior_overlap B hc l s z hz η (u.axis 0)
    (hI (mem_range_self 0)) hηI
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

@[simp] theorem promoteInteriorCoreAxis_axis
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ)
    (hI : range u.axis ⊆ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) :
    (promoteInteriorCoreAxis B hc l s z hz u hI).axis = u.axis := rfl

@[simp] theorem promoteInteriorCoreAxis_period
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ)
    (hI : range u.axis ⊆ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) :
    (promoteInteriorCoreAxis B hc l s z hz u hI).period = u.period := rfl

end WP.V5.Stage1.CorePrimitive
