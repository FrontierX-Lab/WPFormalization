import Papers.WP.Proof.Local.PositiveGenusCore.Loops
import Papers.WP.Proof.External.ConformalStandardPlanarParity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveCoreGenus
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.OrdinaryModelDictionary

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]

/-- Actual genus positivity from a crossing pair on the SAME actual closed
core. The sole planar parity input is its approved literal standard-model
producer; cusp deletion and whole physical boundary matching are proved. -/
theorem actual_closed_core_positive_genus_of_crossing
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (a b : ClosedLoop (finiteCutQuotientSurface Delta hf F hs hd z hz).Point)
    (ha : a.Simple) (hb : b.Simple) (hcross : SingleCrossing a b)
    (hba : ∀t,a.map t∉boundary (pieceGroup Delta F z) (pieceDomain Delta F z))
    (hbb : ∀t,b.map t∉boundary (pieceGroup Delta F z) (pieceDomain Delta F z)) :
    0<(OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus := by
  by_contra hn
  have hg : (OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus=0:=Nat.eq_zero_of_not_pos hn
  have hm:=actual_closed_core_crossing_on_standard_model Delta F z hz hf hs hd a b ha hb hcross hba hbb
  rw [hg] at hm
  obtain ⟨m,a',b',ha',hb',hc',hba',hbb'⟩:=hm
  exact genus_zero_parity m a' b' ha' hb' hba' hbb' hc'

end WP.V5.Local.PositiveCoreGenus
