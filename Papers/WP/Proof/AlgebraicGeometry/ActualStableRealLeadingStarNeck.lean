import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingContacts

/-! Use actual native connectedness and genus, with no chosen graph enumeration. -/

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
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "β" => peripheralCuspClassEquiv S.Source.val l S.P

theorem connected : (K.data l).ConnectedWithin Finset.univ :=
  cut_connected l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β

theorem legal (c : Fin K.extend.D.components) :
    WP.Stable (K.extend.D.genus c) (K.extend.D.boundaryCount c) := by
  let R := S.Source
  let t := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology t.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul t.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact K.stable t c

def star {b : ℕ} {i : Fin S.n} {old : Fin b → Fin S.n}
    (P : Star.Contacts K.extend.D i old) : Star S.g i K.extend.D := by
  let R := S.Source
  let t := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology t.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul t.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact ⟨P.s,fun e => (P.incident e).choose_spec,P.no_outer,P.count.2,
    K.connected t,K.euler t⟩

end NeckCut

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
