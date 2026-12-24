import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNativeCut

/-! Extend the original neck axes to an actual measured parent decomposition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}

open WP.External.HyperbolicPacking WP.V5.Local.BorderedSource WP.V5.Stage1.DisjointCarriers

open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open BasedPair

open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

namespace NeckCut

variable {w : S.Words} (K : NeckCut S r w)
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

def inclusion : Fin r ↪ Fin (pantsDimension S.g S.n) where
  toFun i := (K.slot l).symm (.inl i)
  inj' := fun _ _ h => Sum.inl.inj ((K.slot l).symm.injective h)

theorem extends_axes : ∃ P : S.Decomposition, ∀ i, P.axis (K.inclusion l i) = K.axis i := by
  obtain ⟨P,hP,_⟩ := exists_actual_reference_pants_extending_simple_cut S.Source l S.P
    (actualWPPants S.g S.n S.hs) K.axis K.simple (K.inclusion l)
  exact ⟨P,hP⟩

def along (P : S.Decomposition) (hP : ∀ i, P.axis (K.inclusion l i) = K.axis i) :
    NeckWords S r w where
  a := K.a
  b := K.b
  names := K.names
  pants := P
  D := K.data l
  slot := K.slot l
  neck j := by
    change pslConjugateOrInverse _
      (P.axis (K.inclusion l j)).deck
    rw [hP]
    exact K.neck j

def axes : NeckWords S r w :=
  K.along l (K.extends_axes l).choose (K.extends_axes l).choose_spec

def extend (K : NeckCut S r w) : NeckWords S r w := by
  let R := S.Source
  let t := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology t.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul t.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact K.axes t

end NeckCut

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
