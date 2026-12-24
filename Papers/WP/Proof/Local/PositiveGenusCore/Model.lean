import Papers.WP.Proof.Local.PositiveGenusCore.Necks

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveCoreGenus
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut.CuspPush WP.Geometry.HyperbolicCusps
open WP.Topology

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]

/-- The SAME noncompact quotient core embeds OPENLY in its original compact
standard model after deleting exactly the genuine cusp necks. Its physical
boundary is EXACTLY the preimage of the entire stock boundary; no full-Q
compact PairModel or global metric isometry is asserted. -/
theorem actual_closed_core_open_standard_model
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d)) :
    ∃m : ℕ,∃f : (finiteCutQuotientSurface Delta hf F hs hd z hz).Point →
      StandardOrientable.model (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus m,
      IsOpenEmbedding f ∧
      (∀p,p∈boundary (pieceGroup Delta F z) (pieceDomain Delta F z) ↔
        f p∈StandardOrientable.boundary (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus m) := by
  obtain ⟨Bfree,m,U,_hBF,_hgen,_hcount,_heuler,_huniq,P,_hPfix,SB,_hSB,L,_hL,
    _hZ,_hZcomp,E,_hE,hBoundary⟩:=OriginalBD.borderedGeometry_genus_semantics Delta F z hz hf hs hd
  have hclosed : IsClosed (U.homeomorph '' neckSet Delta F z hz hf hs hd):=
    U.homeomorph.isClosedMap _ (actual_cusp_necks_closed Delta F z hz hf hs hd)
  refine ⟨m,fun p=>(E p).val,?_,hBoundary⟩
  exact hclosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding

end WP.V5.Local.PositiveCoreGenus
