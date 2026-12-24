import Papers.WP.Proof.Local.CoreSL.BoundaryPoints
import Papers.WP.Proof.Local.CoreSL.CoreBoundary
import Papers.WP.Proof.Topology.ActualFiniteCutPhysicalPrimitiveBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.IntrinsicBoundary

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Delta F)

abbrev CutBoundary := boundary (pieceGroup Delta F z) (pieceDomain Delta F z)

def cutBoundaryCount : ℕ := Nat.card (ConnectedComponents (CutBoundary Delta F z))

def cutBoundaryIndex : Fin (cutBoundaryCount Delta F z) ≃ ConnectedComponents (CutBoundary Delta F z) := by
  letI := finite_cut_boundary_components Delta F hs hd z hz
  letI := Fintype.ofFinite (ConnectedComponents (CutBoundary Delta F z))
  exact (Fintype.equivFinOfCardEq (by
    change Fintype.card (ConnectedComponents (CutBoundary Delta F z))=Nat.card (ConnectedComponents (CutBoundary Delta F z))
    exact Nat.card_eq_fintype_card.symm)).symm

def cutBoundaryClass (i : Fin (cutBoundaryCount Delta F z)) :
    BoundaryPrimitiveClass (pieceGroup Delta F z) (pieceDomain Delta F z) :=
  componentPrimitive Delta F z hz hs hd (cutBoundaryIndex Delta F hs hd z hz i)

lemma cutBoundaryClass_component (i : Fin (cutBoundaryCount Delta F z)) :
    boundaryClassComponent (pieceGroup Delta F z) (pieceDomain Delta F z)
      (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)
      (cutBoundaryClass Delta F hs hd z hz i)=cutBoundaryIndex Delta F hs hd z hz i :=
  componentPrimitive_component Delta F z hz hs hd _

def cutBoundaryAxis (i : Fin (cutBoundaryCount Delta F z)) :
    PrimitiveAxis (DeckGroup (pieceGroup Delta F z)) univ :=
  Classes.representative (pieceGroup Delta F z) (cutBoundaryClass Delta F hs hd z hz i).val

lemma cutBoundaryAxis_frontier (i : Fin (cutBoundaryCount Delta F z)) :
    range (cutBoundaryAxis Delta F hs hd z hz i).axis ⊆ _root_.frontier (pieceDomain Delta F z) := by
  unfold cutBoundaryAxis
  rw [classAxisFrame_range]
  exact boundary_class_frame_subset (pieceGroup Delta F z) (pieceDomain Delta F z)
    (pieceDomain_invariant Delta F z) (cutBoundaryClass Delta F hs hd z hz i)

def cutPhysicalPoint (i : Fin (cutBoundaryCount Delta F z)) :
    PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z) :=
  ⟨OrbitSurface.projection (pieceGroup Delta F z) ((cutBoundaryAxis Delta F hs hd z hz i).axis 0),
    _,cutBoundaryAxis_frontier Delta F hs hd z hz i ⟨0,rfl⟩,rfl⟩

lemma cutPhysicalPoint_component (i : Fin (cutBoundaryCount Delta F z)) :
    ConnectedComponents.mk (cutPhysicalPoint Delta F hs hd z hz i) =
      componentEquiv (boundaryPhysicalHomeomorph (pieceGroup Delta F z) (pieceDomain Delta F z)
        (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z))
        (cutBoundaryIndex Delta F hs hd z hz i) := by
  let E := boundaryPhysicalHomeomorph (pieceGroup Delta F z) (pieceDomain Delta F z)
    (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)
  let p := cutPhysicalPoint Delta F hs hd z hz i
  let c := cutBoundaryClass Delta F hs hd z hz i
  have hp : E.symm p ∈ connectedComponent (boundaryClassPoint (pieceGroup Delta F z)
      (pieceDomain Delta F z) (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z) c) := by
    rw [←boundaryClassTrace_component (pieceGroup Delta F z) (pieceDomain Delta F z)
      (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)
      (pieceDomain_locallyGeodesicBoundary Delta F hs hd z hz)]
    exact ⟨_,mem_range_self 0,rfl⟩
  have he := ConnectedComponents.coe_eq_coe'.mpr hp
  change ConnectedComponents.mk (E.symm p)=boundaryClassComponent (pieceGroup Delta F z)
    (pieceDomain Delta F z) (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z) c at he
  rw [cutBoundaryClass_component] at he
  have he' := congrArg (componentEquiv E) he
  simpa only [componentEquiv_mk,Homeomorph.apply_symm_apply] using he'

end WP.V5.Local.CoreSL
