import Papers.WP.Proof.Local.CoreSL.CutBoundaryCatalog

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

lemma cutPhysicalPoint_bijective : Function.Bijective (fun i =>
    ConnectedComponents.mk (cutPhysicalPoint Delta F hs hd z hz i)) := by
  have he : (fun i => ConnectedComponents.mk (cutPhysicalPoint Delta F hs hd z hz i)) =
      fun i => componentEquiv (boundaryPhysicalHomeomorph (pieceGroup Delta F z) (pieceDomain Delta F z)
        (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z))
        (cutBoundaryIndex Delta F hs hd z hz i) := funext (cutPhysicalPoint_component Delta F hs hd z hz)
  rw [he]
  exact (componentEquiv _).bijective.comp (cutBoundaryIndex Delta F hs hd z hz).bijective

lemma cutPhysicalPoint_trace (i : Fin (cutBoundaryCount Delta F z))
    (p : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z)) :
    p.val ∈ OrbitSurface.projection (pieceGroup Delta F z) '' range (cutBoundaryAxis Delta F hs hd z hz i).axis ↔
      ConnectedComponents.mk p=ConnectedComponents.mk (cutPhysicalPoint Delta F hs hd z hz i) := by
  let E := boundaryPhysicalHomeomorph (pieceGroup Delta F z) (pieceDomain Delta F z)
    (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)
  let q := E.symm p
  let c := cutBoundaryClass Delta F hs hd z hz i
  have hh : q.val.val ∈ Classes.trace (pieceGroup Delta F z) c.val ↔
      ConnectedComponents.mk q=cutBoundaryIndex Delta F hs hd z hz i := by
    rw [←cutBoundaryClass_component Delta F hs hd z hz i]
    change q ∈ {b : boundary (pieceGroup Delta F z) (pieceDomain Delta F z) |
      b.val.val ∈ Classes.trace (pieceGroup Delta F z) c.val} ↔ _
    rw [boundaryClassTrace_component (pieceGroup Delta F z) (pieceDomain Delta F z)
      (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)
      (pieceDomain_locallyGeodesicBoundary Delta F hs hd z hz)]
    exact ConnectedComponents.coe_eq_coe'.symm
  change q.val.val ∈ Classes.trace (pieceGroup Delta F z) c.val ↔ _
  rw [hh,cutPhysicalPoint_component Delta F hs hd z hz i]
  have heq : ConnectedComponents.mk p=componentEquiv E (ConnectedComponents.mk q) := by
    rw [componentEquiv_mk]
    exact congrArg ConnectedComponents.mk (E.apply_symm_apply p).symm
  rw [heq]
  exact (componentEquiv E).injective.eq_iff.symm

end WP.V5.Local.CoreSL
