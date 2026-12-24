import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStableKinds

/-! Comparison of the actual restricted child charts at a fixed enumeration. -/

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
variable {S : Fixed} {w : S.Words} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {r : ℕ}
  (K : NeckCut S r w)
open MeasureTheory
variable {E : Type} [MeasurableSpace E] {μ : Measure E}
variable {V : LengthView μ r} {pr : ℝ × ℝ → E} (A : Adapted S V w pr)

variable {k : ℕ}

def ReadOut (C : A.Rim) (ha : C.axis = K.axis) (hD : A.D = K.data l)
    (P : Enumeration (K.data l) k) (x : PositiveLengths r) : Prop :=
  ∃ M : Markings l K P, ∀ (ρ : S.Reps)
    (hρ : (A.read (BorderedWP.toMarkedClass ρ)).1 = x),
    (A.read (BorderedWP.toMarkedClass ρ)).2.2 =
      (componentParts l K A hD P x).assemble
        (fun i => BorderedWP.toMarkedClass (restrictFamily l K A C ha P M x ρ hρ i))

def Matched (K : NeckCut S r w) (A : Adapted S V w pr) (hD : A.D = K.extend.D)
    (C : ∀ G : Offsets S, (G.changed A).Rim) (ha : ∀ G, (C G).axis = K.axis)
    (P : Enumeration K.extend.D k) : Prop :=
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  ∀ x, ∃ G : Offsets S, ReadOut l K (G.changed A) (C G) (ha G) hD P x

theorem Matched.ordered {K : NeckCut S r w} {A : Adapted S V w pr}
    {hD : A.D = K.extend.D} {C : ∀ G : Offsets S, (G.changed A).Rim}
    {ha : ∀ G, (C G).axis = K.axis} {P : Enumeration K.extend.D k}
    {i : Fin S.n} {Y : E → Description}
    (h : Matched K A hD C ha P) (hh : Schedule S i K.extend.D (Y ∘ V.read) P) :
    OrderedSlices i K A C ha Y := by
  intro x
  obtain ⟨G,M,hm⟩ := h x
  exact ⟨G,hD,k,P,M,hh.root,hh.lengths K.legal x,hm⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
