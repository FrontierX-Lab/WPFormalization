import Papers.WP.Proof.Local.CoreEnds.ActualMarkedCatalog
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels

/-! The prescribed physical boundary labels identify the actual primitive
frontier circles on the same compact finite-cut core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreEnds WP.V5.Local.CoreMarking WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.CoreSL WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels

private theorem boundaryClassComponent_domain_cast {G : Subgroup SL(2, ℝ)} [IsCancelSMul G ℍ]
    {C C' : Set ℍ} (h : C = C') (hi : Invariant G C) (hc : IsClosed C)
    (hi' : Invariant G C') (hc' : IsClosed C') (q : BoundaryPrimitiveClass G C) :
    Equiv.cast (congrArg (fun U => ConnectedComponents (boundary G U)) h)
      (boundaryClassComponent G C hi hc q) =
    boundaryClassComponent G C' hi' hc' ⟨q.val,h ▸ q.property⟩ := by
  subst C'
  rfl

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
variable (hD : pieceGroup Δ F z = l.group)
variable (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "A" => CoreCover.coreDomain (Deck Γ)
local notation "L" => coherentLiftOnEqualSubgroup l D hD

/-- Each original target boundary label selects exactly its literal
physical circle of the marked compact cut. -/
def labelledCutBoundaryEquiv {k : ℕ} (B : BoundarySystem Γ k) :
    Fin k ≃ ConnectedComponents (boundary D C) :=
  (nativeBoundaryComponentEquiv Γ L B).symm.trans
    (Equiv.cast (congrArg (fun U => ConnectedComponents (boundary D U)) hC.symm))

/-- The labelled physical circle carries the specified original primitive
PSL generator up to genuine deck conjugacy and inversion. -/
theorem labelledCutBoundary_generator {k : ℕ} (B : BoundarySystem Γ k) (i : Fin k) :
    pslConjugateOrInverse
      (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC
        (.inl (labelledCutBoundaryEquiv Δ F z Γ l hD hC B i))).generator
      (B.axis i).deck := by
  let m := L
  let : IsCancelSMul m.group ℍ := SubgroupLoops.free_of_le D Δ (pieceGroup_le Δ F z)
  let : DiscreteTopology m.group := SubgroupLoops.discrete_of_le D Δ (pieceGroup_le Δ F z)
  let j := labelledCutBoundaryEquiv Δ F z Γ l hD hC B i
  let bc := nativeBoundaryPrimitive Γ m B i
  let ct : BoundaryPrimitiveClass D C := ⟨bc.val,hC.symm ▸ bc.property⟩
  let hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  have hgeoA : LocallyGeodesicBoundary A := hC ▸ hgeo
  have hCj : boundaryClassComponent D C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
      ct = j := by
    let hE := Equiv.cast (congrArg (fun U => ConnectedComponents (boundary D U)) hC.symm)
    have hCast := boundaryClassComponent_domain_cast (G := D) hC.symm (core_invariant_sl Γ m)
      (CoreCover.coreDomain_closed (Deck Γ)) (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) bc
    have hi : boundaryClassComponent m.group A (core_invariant_sl Γ m)
        (CoreCover.coreDomain_closed (Deck Γ)) bc = (nativeBoundaryComponentEquiv Γ m B).symm i := by
      apply (nativeBoundaryComponentEquiv Γ m B).injective
      rw [Equiv.apply_symm_apply]
      change B.componentIndex.symm
        (componentEquiv (coreBoundaryHomeomorph Γ m)
          (boundaryClassComponent m.group A (core_invariant_sl Γ m)
            (CoreCover.coreDomain_closed (Deck Γ)) bc)) = i
      rw [nativeBoundaryPrimitive_component Γ m B hgeoA,Equiv.symm_apply_apply]
    exact hCast.symm.trans (congrArg hE hi)
  have hClass : markedBoundaryPrimitiveClass Δ F hs hd z hz j = ct := by
    apply boundaryClassComponent_injective D C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) hgeo
    exact (markedBoundaryPrimitiveClass_component Δ F hs hd z hz j).trans hCj.symm
  let a := markedBoundaryPrimitiveAxis Δ F hs hd z hz j
  let b := axisToNative Γ m (B.axis i)
  have hEq : Classes.classOf D a = Classes.classOf D b := congrArg Subtype.val hClass
  have hb : (axisDeckEquiv Γ m) b.deck = (B.axis i).deck :=
    (axisDeckEquiv Γ m).apply_symm_apply (B.axis i).deck
  obtain ⟨t,ht|ht⟩ := (Classes.class_eq_iff D a b).mp hEq
  · refine ⟨axisDeckEquiv Γ m t,Or.inl ?_⟩
    change (B.axis i).deck = (axisDeckEquiv Γ m) t *
      (axisDeckEquiv Γ m) a.deck * ((axisDeckEquiv Γ m) t)⁻¹
    simpa only [map_mul,map_inv,hb] using congrArg (axisDeckEquiv Γ m) ht
  · refine ⟨axisDeckEquiv Γ m t,Or.inr ?_⟩
    change (B.axis i).deck = (axisDeckEquiv Γ m) t *
      ((axisDeckEquiv Γ m) a.deck)⁻¹ * ((axisDeckEquiv Γ m) t)⁻¹
    simpa only [map_mul,map_inv,hb] using congrArg (axisDeckEquiv Γ m) ht

end WP.V5.Local.MarkedReference
