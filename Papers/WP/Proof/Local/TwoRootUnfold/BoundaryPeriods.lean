import Papers.WP.Proof.Local.CoreSL.BoundaryFactory

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.TwoRootUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking WP.V5.Local.CoreSL
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.IntrinsicBoundary

/-- The normal actual finite-cut boundary factory has EXACTLY the original
whole formal perimeter, not just the right number of boundary components.
Physical coincident ambient sides remain separate labels. -/
theorem exists_boundarySystem_of_cut_with_exact_period_sum
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) [IsCancelSMul l.group ℍ]
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Delta F) (hf : OrbitSurface.area Delta univ ≠ ⊤)
    (hgroup : pieceGroup Delta F z=l.group)
    (hdomain : pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group) :
    ∃ (k : ℕ) (beta : BoundarySystem Gamma k),
      (∑ i, beta.lengths i)=boundaryLength (boundaryRealization Delta F z hz hf hs hd) ∧ k ≤ 2*F.card := by
  let k := cutBoundaryCount Delta F z
  have hsum : (∑ i : Fin k, (cutBoundaryAxis Delta F hs hd z hz i).period) =
      boundaryLength (boundaryRealization Delta F z hz hf hs hd) := by
    rfl
  have hcat : ∃ r : Fin k → PrimitiveAxis (DeckGroup (pieceGroup Delta F z)) univ,
      ∃ hfr : ∀ i, range (r i).axis ⊆ _root_.frontier (pieceDomain Delta F z),
      Function.Bijective (fun i => ConnectedComponents.mk
        (⟨OrbitSurface.projection (pieceGroup Delta F z) ((r i).axis 0),
          _,hfr i ⟨0,rfl⟩,rfl⟩ : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z))) ∧
      (∀ (i : Fin k) (p : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z)),
        p.val ∈ OrbitSurface.projection (pieceGroup Delta F z) '' range (r i).axis ↔
          ConnectedComponents.mk p=ConnectedComponents.mk
            (⟨OrbitSurface.projection (pieceGroup Delta F z) ((r i).axis 0),
              _,hfr i ⟨0,rfl⟩,rfl⟩ : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z))) ∧
      (∑ i, (r i).period)=boundaryLength (boundaryRealization Delta F z hz hf hs hd) :=
    ⟨cutBoundaryAxis Delta F hs hd z hz,cutBoundaryAxis_frontier Delta F hs hd z hz,
      cutPhysicalPoint_bijective Delta F hs hd z hz,cutPhysicalPoint_trace Delta F hs hd z hz,hsum⟩
  rw [hgroup,hdomain] at hcat
  obtain ⟨r,hfr,hbij,ht,hperiod⟩ := hcat
  refine ⟨k,boundarySystemOfSL Gamma l _ rfl r hfr hbij ht,?_,?_⟩
  · exact hperiod
  · exact finite_cut_boundary_count_le Delta F hs hd z hz

end WP.V5.Stage1.TwoRootUnfold
