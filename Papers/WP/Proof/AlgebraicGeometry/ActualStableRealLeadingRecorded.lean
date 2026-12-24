import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCharts

/-! Recognize both physical placements using actual fixed reference chamber charts. -/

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


variable {Y : Fin d → Fixed} {m : ℕ}

open MeasureTheory
variable {E : Type} [MeasurableSpace E] {μ : Measure E}
variable {V : LengthView μ r} {pr : ℝ × ℝ → E} {A : Adapted S V w pr}

def Recorded (K : NeckCut S r w) (A : Adapted S V w pr) (C : A.Rim)
    (ha : C.axis = K.axis) (Y : E → Description) : Prop :=
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  ∃ hD, Charts l K A C ha hD Y

theorem Recorded.holonomy {K : NeckCut S r w} {C : A.Rim} {ha : C.axis = K.axis}
    {Y : E → Description} (h : Recorded K A C ha Y) : Holonomy K A Y := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨_,hh⟩ := h
  exact Charts.witness l K A hh

def ExitCharts (S : Fixed) (Y : ℝ → Description) (w : S.Words) : Prop :=
  ∃ (K : NeckCut S 1 w) (P : K.Completion) (G : Offsets S) (h : (K.selected P).Supported),
    Recorded K _ ((K.selected P).outerRim G h) (funext (K.selected_axis P)) Y

def ReturnCharts (S : Fixed) (Y : ℝ × ℝ → Description) (w : S.Words) : Prop :=
  ∃ (K : NeckCut S 2 w) (P : K.Completion) (G : Offsets S) (h : (K.selected P).Supported),
    Recorded K _ ((K.selected P).innerRim G h) (funext (K.selected_axis P)) Y

theorem ExitCharts.holonomy {Y : ℝ → Description} (h : ExitCharts S Y w) :
    ExitHolonomy S Y w := by
  obtain ⟨K,P,G,hs,hg⟩ := h
  exact ⟨K,P,G,hs,hg.holonomy⟩

theorem ReturnCharts.holonomy {Y : ℝ × ℝ → Description} (h : ReturnCharts S Y w) :
    ReturnHolonomy S Y w := by
  obtain ⟨K,P,G,hs,hg⟩ := h
  exact ⟨K,P,G,hs,hg.holonomy⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
