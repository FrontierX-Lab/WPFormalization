import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.DisjointCarriers.SewnMarkedBoundaryReadout

/-! Reading the ambient primitive word of each original native boundary
in the unchanged factory order of the actual intrinsic pieces. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.BorderedSource WP.V5.Local.CoreSL WP.V5.ActualCutFibre
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding WP.V5.Local.Representation
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory FiniteCut.IntrinsicBoundary WP.Geometry.HyperbolicCusps

universe u v

variable (B : BorderedGeometry.{u,v}) (hComplete : B.surface.domain = univ)
  (hReg : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface)) {n r : ℕ}

local instance actualWordDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance actualWordFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => WP.V5.Stage1.OriginalMarkedCut.cutData B hComplete l κ hi hs hd β
local notation "hf" => source_lift_finite_area B.surface hComplete l
local notation "F" => orderedCut l.group κ
local notation "hS" => orderedCut_simple l.group κ hs
local notation "hD" => orderedCut_disjoint l.group κ hd

local notation "z[" c "]" => componentPoint B hComplete l κ hi hs hd β c
local notation "hz[" c "]" => GlobalFactory.lift_mem l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "R" => sourceGroup B.surface hReg
local notation "m[" c "]" => componentLift B hReg l F (z[c])
local notation "hSub[" c "]" => subgroupPSL_le R (cutStabilizer R l F (z[c]))
local notation "Side[" c "]" => WP.V5.Stage1.OriginalMarkedCut.halfSideEquiv B hComplete l κ hi hs hd β c

/-- The primitive element of each actual physical boundary is conjugate,
up to inversion, to the original ambient element of its signed half-side. -/
theorem actual_component_boundary_ambient_word (c : Fin (D).components)
    (j : Fin (WP.V5.Stage1.OriginalMarkedCut.pieceAt B hComplete l κ hi hs hd β c).model.boundaries) :
    pslConjugateOrInverse (nativeReferencePSLAxis R l (κ ((Side[c]) j).val.1)).deck
      (Subgroup.inclusion (hSub[c]) ((componentBoundaries B hComplete hReg l κ hi hs hd β c).axis j).deck) := by
  let a := cutBoundaryAxis l.group F hS hD (z[c]) (hz[c]) (boundaryOrder B hComplete l F hS hD (z[c]) (hz[c]) j)
  let u := promoteCutAxis l.group F (z[c]) (hz[c]) hS hD a
  let E : DeckGroup l.group ≃* Deck R := (deckEquiv l.group).symm.trans l.equivalence
  let : IsCancelSMul (m[c]).group ℍ := inferInstanceAs (IsCancelSMul (pieceGroup l.group F (z[c])) ℍ)
  have hClass : Classes.classOf l.group u =
      Classes.classOf l.group (Classes.representative l.group (κ ((Side[c]) j).val.1)) := by
    rw [Classes.class_representative]
    change Classes.classOf l.group (promoteCutAxis l.group F (z[c]) (hz[c]) hS hD a) = _
    rw [← ambientPrimitiveImage_class]
    change ambientPrimitiveImage l.group F (z[c]) (hz[c]) hS hD
      (Classes.classOf _ (Classes.representative _ (cutBoundaryClass l.group F hS hD (z[c]) (hz[c])
        (boundaryOrder B hComplete l F hS hD (z[c]) (hz[c]) j)).val)) = _
    rw [Classes.class_representative, boundaryAxis_class]
    exact FiniteCut.MarkedCut.boundary_eq l.group κ hi hs hd hf β c j
  have hDeck :
      Subgroup.inclusion (hSub[c]) ((componentBoundaries B hComplete hReg l κ hi hs hd β c).axis j).deck =
        E u.deck := by
    apply Subtype.ext
    let f := (deckEquiv (m[c]).group).symm a.deck
    have h₁ : (((componentBoundaries B hComplete hReg l κ hi hs hd β c).axis j).deck : PSL2) =
        ((m[c]).equivalence f : PSL2) := rfl
    have h₂ : (E u.deck : PSL2) = (l.equivalence (Subgroup.inclusion (pieceGroup_le l.group F (z[c])) f) : PSL2) := by
      change (l.equivalence ((deckEquiv l.group).symm ((deckEquiv l.group)
        (Subgroup.inclusion (pieceGroup_le l.group F (z[c])) f))) : PSL2) = _
      rw [MulEquiv.symm_apply_apply]
    rw [Subgroup.coe_inclusion, h₁, h₂, ← (m[c]).projects, ← l.projects]
    rfl
  rw [hDeck]
  change pslConjugateOrInverse (Γ := R) (E (Classes.representative l.group (κ ((Side[c]) j).val.1)).deck) (E u.deck)
  obtain ⟨d,hd₀ | hd₀⟩ := (Classes.class_eq_iff l.group _ _).mp hClass.symm
  · refine ⟨E d,Or.inl ?_⟩
    simpa only [map_mul,map_inv] using congrArg E hd₀
  · refine ⟨E d,Or.inr ?_⟩
    simpa only [map_mul,map_inv] using congrArg E hd₀

end WP.V5.GenuineChildCut
