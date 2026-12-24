import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWitness

/-! It suffices to read the actual marked child holonomy on the neck level sets. -/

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


def Holonomy (K : NeckCut S r w) (A : Adapted S V w pr) (Y : E → Description) : Prop :=
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  ∀ x, Witness l K A x (Y (V.read x))

theorem Holonomy.measures {K : NeckCut S r w} {Y : E → Description}
    (h : Holonomy K A Y) (i : Fin r) (C : A.Rim) (ha : C.axis = K.axis) : C.Measures Y := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact measurements l K A i C ha Y h

theorem NeckCut.selected_axis (K : NeckCut S r w) (P : K.Completion) (j : Fin r) :
    (K.selected P).pants.axis ((K.selected P).slot.symm (.inl j)) = K.axis j := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact (P.property j).trans ((K.extends_axes l).choose_spec j)

def ExitHolonomy (S : Fixed) (Y : ℝ → Description) (w : S.Words) : Prop :=
  ∃ (K : NeckCut S 1 w) (P : K.Completion) (G : Offsets S), (K.selected P).Supported ∧
    Holonomy K (G.changed ((K.selected P).outer (exists_chart P.val).some)) Y

def ReturnHolonomy (S : Fixed) (Y : ℝ × ℝ → Description) (w : S.Words) : Prop :=
  ∃ (K : NeckCut S 2 w) (P : K.Completion) (G : Offsets S), (K.selected P).Supported ∧
    Holonomy K (G.changed ((K.selected P).inner (exists_chart P.val).some)) Y

theorem ExitHolonomy.one {Y : ℝ → Description} (h : ExitHolonomy S Y w) : OneNeck S Y w := by
  obtain ⟨K,P,G,hs,hg⟩ := h
  exact ⟨K,P,G,hs,hg.measures 0 ((K.selected P).outerRim G hs) (funext (K.selected_axis P))⟩

theorem ReturnHolonomy.two {Y : ℝ × ℝ → Description} (h : ReturnHolonomy S Y w) :
    TwoNecks S Y w := by
  obtain ⟨K,P,G,hs,hg⟩ := h
  exact ⟨K,P,G,hs,hg.measures 0 ((K.selected P).innerRim G hs) (funext (K.selected_axis P))⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
