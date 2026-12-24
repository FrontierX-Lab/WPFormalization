import Papers.WP.Proof.Local.CoreSL.BoundaryFactory
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.NativePantsBoundaryPeriod
open Set WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CoreSL WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.IntrinsicBoundary
open scoped UpperHalfPlane MatrixGroups

/-- The actual SL boundary catalogue and the original native whole-model
boundary realization use the SAME physical component labels and true periods. -/
theorem cut_boundary_axis_period
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (j : Fin (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries) :
    (cutBoundaryAxis Delta F hs hd z hz j).period =
      (OriginalBD.borderedGeometry Delta F z hz hf hs hd).curves.length
        ((boundaryRealization Delta F z hz hf hs hd).curve j) := by
  rfl

/-- The SAME complete PSL boundary system can be chosen preserving EVERY
original native physical slot and its period. No label is inferred solely
from the number of boundary components or an ambient shadow. -/
theorem exists_boundarySystem_with_native_periods
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) [IsCancelSMul l.group ℍ]
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hgroup : pieceGroup Delta F z=l.group)
    (hdomain : pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group) :
    ∃ bd : BoundarySystem Gamma (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries,
      ∀ j,bd.lengths j=(OriginalBD.borderedGeometry Delta F z hz hf hs hd).curves.length
        ((boundaryRealization Delta F z hz hf hs hd).curve j) := by
  let N := (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries
  have hcat : ∃ r : Fin N → PrimitiveAxis (DeckGroup (pieceGroup Delta F z)) univ,
      ∃ hfr : ∀ i,range (r i).axis⊆_root_.frontier (pieceDomain Delta F z),
      Function.Bijective (fun i => ConnectedComponents.mk
        (⟨OrbitSurface.projection (pieceGroup Delta F z) ((r i).axis 0),
          _,hfr i ⟨0,rfl⟩,rfl⟩ : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z))) ∧
      (∀ (i : Fin N) (p : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z)),
        p.val∈OrbitSurface.projection (pieceGroup Delta F z) '' range (r i).axis ↔
          ConnectedComponents.mk p=ConnectedComponents.mk
            (⟨OrbitSurface.projection (pieceGroup Delta F z) ((r i).axis 0),
              _,hfr i ⟨0,rfl⟩,rfl⟩ : PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z))) ∧
      (∀ j,(r j).period=(OriginalBD.borderedGeometry Delta F z hz hf hs hd).curves.length
        ((boundaryRealization Delta F z hz hf hs hd).curve j)) :=
    ⟨cutBoundaryAxis Delta F hs hd z hz,cutBoundaryAxis_frontier Delta F hs hd z hz,
      cutPhysicalPoint_bijective Delta F hs hd z hz,cutPhysicalPoint_trace Delta F hs hd z hz,
      cut_boundary_axis_period Delta F z hz hf hs hd⟩
  rw [hgroup] at hcat
  obtain ⟨r,hfr,hbij,htrace,hperiod⟩ := hcat
  exact ⟨boundarySystemOfSL Gamma l _ hdomain r hfr hbij htrace,hperiod⟩

end WP.V5.Stage1.NativePantsBoundaryPeriod
