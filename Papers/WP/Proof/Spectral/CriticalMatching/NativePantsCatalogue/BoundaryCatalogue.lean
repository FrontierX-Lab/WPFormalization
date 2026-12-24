import Papers.WP.Proof.Local.CoreSL.BoundaryFactory
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.NativePantsCatalogue
open Set
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CoreSL WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge ConvexDomain FiniteCut
open scoped UpperHalfPlane MatrixGroups

/-- The full original finite-cut primitive boundary catalogue gives a full
ONE-boundary PSL system on the same actual Gamma and Nielsen core. No circle
is identified by its shadow in a larger ambient quotient. -/
theorem exists_one_boundarySystem_of_cut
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
    Nonempty (BoundarySystem Gamma 1) := by
  obtain ⟨k,⟨bd⟩,_hk⟩ := exists_boundarySystem_of_cut Gamma l Delta F hs hd z hz hgroup hdomain
  have hnat : Nat.card (ConnectedComponents
      (PhysicalBoundary (pieceGroup Delta F z) (pieceDomain Delta F z)))=1 := by
    rw [←Nat.card_congr (componentEquiv (boundaryPhysicalHomeomorph
      (pieceGroup Delta F z) (pieceDomain Delta F z)
      (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)))]
    exact hb
  rw [hgroup] at hnat
  have hc : Nat.card (ConnectedComponents (CoreBoundary Gamma))=1 := by
    rw [←Nat.card_congr (componentEquiv (physicalCoreHomeomorph Gamma l
      (pieceDomain Delta F z) hdomain))]
    exact hnat
  have hk : k=1 := by
    have hh := Nat.card_congr bd.componentIndex
    simpa only [Nat.card_fin,hc] using hh
  subst k
  exact ⟨bd⟩

end WP.V5.Stage1.NativePantsCatalogue
