import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChildProduct

/-! Recognize a trivalent labelled chamber among the actual child markings. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable


open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


theorem trivalent_group (Z : Fixed) (hg : Z.g = 0) (hn : Z.n = 3) : Subsingleton Z.G := by
  obtain ⟨g,n,h,L,p⟩ := Z
  change g = 0 at hg
  change n = 3 at hn
  subst g n
  exact BorderedWP.TraceCoordinates.actual_pants_mappingClass_subsingleton (actualWPPants 0 3 h)
    (actualGeometricMarkingGroup (actualWPPeripheral 0 3 h))

theorem trivalent (hs : IsSimpleCut S.Source.val a) (i₀ : Fin r) (v : Vertex S.Source.val a)
    (Z : Fixed) (hg : Z.g = 0) (hn : Z.n = 3)
    (J : Deck Z.Source.val ≃* CutTree.componentStabilizer S.Source.val a v)
    (K : ℍ ≃ₜ ℍ) (hK : IsotopicToIdentity K)
    (hJ : ∀ (x : Deck Z.Source.val) y, K ((x : PSL2) • y) = ((J x).val : PSL2) • K y)
    (hc : ∀ i, (∃ j, pslConjugateOrInverse (S.P.generator j) (J (Z.P.generator i)).val) ∨
      (∃ j, pslConjugateOrInverse (a j).deck (J (Z.P.generator i)).val))
    (hb : ∃ x y : Deck Z.Source.val, label (J x).val (J y).val = w) :
    Nonempty (RootChamber S w a) := by
  obtain ⟨g,n,h,L,p⟩ := Z
  change g = 0 at hg
  change n = 3 at hn
  subst g n
  exact ⟨⟨hs,i₀,v,actualWPReference 0 3 h,actualWPPeripheral 0 3 h,actualWPPants 0 3 h,
    J,K,hK,hJ,hc,hb⟩⟩

def NeckCut.carrier (K : NeckCut S r w) (ha : K.axis = a) (C : RootChamber S w a) :
    MulAction.stabilizer S.G w ≃* referenceOrderedOrientedStabilizer S.M a := by
  subst a
  exact K.identify C

theorem NeckCut.carrier_val (K : NeckCut S r w) (ha : K.axis = a) (C : RootChamber S w a)
    (u : MulAction.stabilizer S.G w) : (K.carrier ha C u).val.val = u.val := by
  subst a
  exact (K.oriented u).choose_spec

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
