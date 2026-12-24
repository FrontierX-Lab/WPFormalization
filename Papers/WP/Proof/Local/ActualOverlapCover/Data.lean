import Papers.WP.Proof.Local.ActualOverlapCover.Ambient
import Papers.WP.Proof.Local.ActualOverlapCover.Literal
import Papers.WP.Proof.Local.FunnelConfinement.Frame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.OverlapCover
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.BasedCarrier WP.V5.Local.TupleAnnular WP.V5.Local.SupportEvent
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- Literal printed 4 Lambda_0 budget, independent of source genus/cusps. -/
def overlapBudget (R : ℝ) (j : ℕ) : ℝ:=4*(2*R*(2*(j : ℝ)+(2*(j : ℝ))^2))

/-- The ORIGINAL actual two-tuple overlap event. Only original word
families, actual nonannular clusters and physical support intersection occur.
There is no carrier-record/coset/expectation result in this definition. -/
def physicalOverlapPair {j : ℕ}
    (p : PrimitiveDeckTuple (sourceGroup B.surface h) j×PrimitiveDeckTuple (sourceGroup B.surface h) j) : Prop:=
  ∃(D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(p.1.val i : PSL2))))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords (fun i=>(p.2.val i : PSL2))))
    (s : SupportCluster B hc h (shortBasedWords (fun i=>(p.1.val i : PSL2))) D)
    (t : SupportCluster B hc h (shortBasedWords (fun i=>(p.2.val i : PSL2))) E),
    (filledInterior B hc h (shortBasedWords (fun i=>(p.1.val i : PSL2))) D SP s∩
      filledInterior B hc h (shortBasedWords (fun i=>(p.2.val i : PSL2))) E SP t).Nonempty

/-- Actual source window pairs at two independent ORIGINAL frames. -/
def SourcePair (R : ℝ) (j : ℕ) (z w : PSL2) :=
  {p : PrimitiveDeckTuple (sourceGroup B.surface h) j×PrimitiveDeckTuple (sourceGroup B.surface h) j //
    physicalOverlapPair B hc h SP p ∧ z∈windowFrames (sourceGroup B.surface h) R j p.1 ∧
      w∈windowFrames (sourceGroup B.surface h) R j p.2}

/-- Actual code objects: ONE original bounded carrier, TWO literal ambient
cosets and TWO ordered primitive tuples in its PREASSIGNED actual group. -/
def PairCode (R : ℝ) (j : ℕ) :=
  ΣY : PhysicalBoundedCarrier B hc SP (overlapBudget R j) (overlapBudget R j),
    (Deck (sourceGroup B.surface h)⧸RecordProduct.recordSubgroup B hc h l beta SP Y.val)×
    (Deck (sourceGroup B.surface h)⧸RecordProduct.recordSubgroup B hc h l beta SP Y.val)×
    PrimitiveDeckTuple (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val j×
    PrimitiveDeckTuple (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val j

/-- Plain PSL tuples reconstructed from the actual code; the code may
OVERCOUNT subgroup primitives not primitive in the ambient group. We do not
pretend every such code defines an ambient PrimitiveDeckTuple. -/
def codeTuplePair {R : ℝ} {j : ℕ} (c : PairCode B hc h l beta SP R j) :
    (Fin j→PSL2)×(Fin j→PSL2):=
  ((fun i=>(c.2.1.out : PSL2)*(c.2.2.2.1.val i : PSL2)*(c.2.1.out : PSL2)⁻¹),
    (fun i=>(c.2.2.1.out : PSL2)*(c.2.2.2.2.val i : PSL2)*(c.2.2.1.out : PSL2)⁻¹))

/-- The literal code root/window condition, not an assumed cover result. -/
def codeActive {R : ℝ} {j : ℕ} (z w : PSL2) (c : PairCode B hc h l beta SP R j) : Prop:=
  let Y:=c.1
  let q0:=carrierRecord B hc l beta SP Y.val
  let S:=recordSurface B hc l q0.catalogue q0.simple q0.disjoint beta q0.root
  let K:=(starGroup B hc l beta h q0).val
  ((c.2.1.out : PSL2)⁻¹*z)∈windowFrames K R j c.2.2.2.1 ∧
  ((c.2.2.1.out : PSL2)⁻¹*w)∈windowFrames K R j c.2.2.2.2 ∧
  infDist ((c.2.1.out : PSL2)⁻¹•(z•UpperHalfPlane.I)) S.domain≤R/2 ∧
  infDist ((c.2.2.1.out : PSL2)⁻¹•(w•UpperHalfPlane.I)) S.domain≤R/2

end WP.V5.Stage1.OverlapCover
