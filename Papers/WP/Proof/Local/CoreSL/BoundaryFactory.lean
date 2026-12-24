import Papers.WP.Proof.Local.CoreSL.BoundaryTransport
import Papers.WP.Proof.Local.CoreSL.BoundaryCatalogFacts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge ConvexDomain FiniteCut

/-- A genuine complete formal-boundary system is constructed by the original
finite-cut physical primitive factory, then transported through the GIVEN
coherent lift and exact physical group/domain identities. No boundary existence
or desired carrier identity is a field. The two sides of a nonseparating cut
remain distinct components in the subgroup's OWN quotient. -/
theorem exists_boundarySystem_of_cut
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) [IsCancelSMul l.group ℍ]
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Delta F)
    (hgroup : pieceGroup Delta F z=l.group)
    (hdomain : pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group) :
    ∃ k : ℕ, Nonempty (BoundarySystem Gamma k) ∧ k ≤ 2*F.card := by
  let k := cutBoundaryCount Delta F z
  have hcat : ∃ r : Fin k → PrimitiveAxis (DeckGroup (pieceGroup Delta F z)) univ,
      ∃ hfr : ∀ i, range (r i).axis ⊆ _root_.frontier (pieceDomain Delta F z),
      Function.Bijective (fun i => ConnectedComponents.mk
        (⟨OrbitSurface.projection (pieceGroup Delta F z) ((r i).axis 0),
          _,hfr i ⟨0,rfl⟩,rfl⟩ : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z))) ∧
      ∀ (i : Fin k) (p : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z)),
        p.val ∈ OrbitSurface.projection (pieceGroup Delta F z) '' range (r i).axis ↔
          ConnectedComponents.mk p=ConnectedComponents.mk
            (⟨OrbitSurface.projection (pieceGroup Delta F z) ((r i).axis 0),
              _,hfr i ⟨0,rfl⟩,rfl⟩ : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z)) :=
    ⟨cutBoundaryAxis Delta F hs hd z hz,cutBoundaryAxis_frontier Delta F hs hd z hz,
      cutPhysicalPoint_bijective Delta F hs hd z hz,cutPhysicalPoint_trace Delta F hs hd z hz⟩
  rw [hgroup,hdomain] at hcat
  obtain ⟨r,hfr,hbij,ht⟩ := hcat
  refine ⟨k,⟨boundarySystemOfSL Gamma l _ rfl r hfr hbij ht⟩,?_⟩
  exact finite_cut_boundary_count_le Delta F hs hd z hz

end WP.V5.Local.CoreSL
