import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSliceCharts

/-! Independent choices at different physical lengths suffice for the measured placement. -/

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


def Piecewise (K : NeckCut S r w) (A : Adapted S V w pr)
    (C : ∀ G : Offsets S, (G.changed A).Rim) (ha : ∀ G, (C G).axis = K.axis)
    (Y : E → Description) : Prop :=
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  ∀ x, ∃ G : Offsets S, ∃ hD,
    SliceCharts l K (G.changed A) (C G) (ha G) hD x (Y (V.read x))

theorem Piecewise.sewn {K : NeckCut S r w} {C : ∀ G : Offsets S, (G.changed A).Rim}
    {ha : ∀ G, (C G).axis = K.axis} {Y : E → Description}
    (h : Piecewise K A C ha Y) (i : Fin r) : PointwiseSewing S V Y w pr := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  refine ⟨A,fun x => ?_⟩
  obtain ⟨G,hD,hh⟩ := h x
  exact ⟨G,Witness.sewing l K (G.changed A) i (C G) (ha G)
    (SliceCharts.witness l K (G.changed A) hh)⟩

def ExitSlices (S : Fixed) (Y : ℝ → Description) (w : S.Words) : Prop :=
  ∃ (K : NeckCut S 1 w) (P : K.Completion) (h : (K.selected P).Supported),
    Piecewise K ((K.selected P).outer (exists_chart P.val).some)
      (fun G => (K.selected P).outerRim G h) (fun _ => funext (K.selected_axis P)) Y

def ReturnSlices (S : Fixed) (Y : ℝ × ℝ → Description) (w : S.Words) : Prop :=
  ∃ (K : NeckCut S 2 w) (P : K.Completion) (h : (K.selected P).Supported),
    Piecewise K ((K.selected P).inner (exists_chart P.val).some)
      (fun G => (K.selected P).innerRim G h) (fun _ => funext (K.selected_axis P)) Y

theorem ExitSlices.placement {Y : ℝ → Description} (h : ExitSlices S Y w) :
    Nonempty (Placement S ray Y w Prod.snd) := by
  obtain ⟨K,P,hs,hg⟩ := h
  exact (hg.sewn 0).placement

theorem ReturnSlices.placement {Y : ℝ × ℝ → Description} (h : ReturnSlices S Y w) :
    Nonempty (Placement S quadrant Y w id) := by
  obtain ⟨K,P,hs,hg⟩ := h
  exact (hg.sewn 0).placement

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
