import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.BoundaryPeriods

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.NativePantsBoundaryPeriod
open Set
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.IntrinsicBoundary
open scoped UpperHalfPlane MatrixGroups

/-- Preserve the full native physical index through the exact ONE-boundary
cardinality equality. The original slot is transported, not discarded. -/
theorem exists_one_boundarySystem_with_native_periods
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) [IsCancelSMul l.group ℍ]
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hgroup : pieceGroup Delta F z=l.group)
    (hdomain : pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    (hb : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries=1) :
    ∃ bd : BoundarySystem Gamma 1,
      ∀ j,bd.lengths (Fin.cast hb j)=
        (OriginalBD.borderedGeometry Delta F z hz hf hs hd).curves.length
          ((boundaryRealization Delta F z hz hf hs hd).curve j) := by
  have convert (n : ℕ) (hn : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).boundaries=n) :
      ∃ bd : BoundarySystem Gamma n,
        ∀ j,bd.lengths (Fin.cast hn j)=
          (OriginalBD.borderedGeometry Delta F z hz hf hs hd).curves.length
            ((boundaryRealization Delta F z hz hf hs hd).curve j) := by
    subst n
    exact exists_boundarySystem_with_native_periods Gamma l Delta F z hz hf hs hd hgroup hdomain
  exact convert 1 hb

end WP.V5.Stage1.NativePantsBoundaryPeriod
