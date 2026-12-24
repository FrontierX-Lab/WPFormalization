import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftProfile

/-! Unweighted tests with every successive waist carried by the retained chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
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
namespace Graft

open scoped ENNReal

variable {S : Fixed} {w : S.Words} (K : NeckCut S 1 w)
open MeasureTheory Filter
local notation "ℓ" => classicalLift (Deck S.Source.val) S.Source.val.property.2
attribute [local instance] disc free


variable (P : Enumeration K.extend.D 1)

abbrev Placement := Markings ℓ K P
def link (M : Placement K P) : (retained K P).Words → S.Words := liftWords ℓ K P M

inductive DisjointEvent : (Y : Fixed) → List ℝ → Tests Y → Prop
  | nil (Y : Fixed) : DisjointEvent Y [] univ
  | cons {Y : Fixed} {i j : Fin Y.n} {v : Y.Words} {r : ℝ} {q : List ℝ}
      (hv : Ends Y i j v) (hi : Y.L i = 0) (hj : Y.L j = 0)
      (hr : 0 < r) (hb : r ≤ ShortExit.bound)
      (C : NeckCut Y 1 v) (E : Enumeration C.extend.D 1)
      (he : E.index E.root = C.extend.D.cuspVertex i) (M : Placement C E)
      {D : Tests (retained C E)} (hD : DisjointEvent (retained C E) q D) :
      DisjointEvent Y (r :: q) (graft v r (link C E M) D)

theorem regular {q : List ℝ} {B : Tests S} (h : DisjointEvent S q B) :
    Invariant B ∧ MeasurableSet B := by
  induction h with
  | nil => exact ⟨fun _ _ => Iff.rfl,MeasurableSet.univ⟩
  | cons _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨invariant_graft _ _ _ _,measurable_graft _ _ _ ih.2⟩

variable {i j : Fin S.n} {R : ℝ} (U : Profile S)

theorem moved (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w)
    (hR : R ≤ ShortExit.bound) (hc : P.index P.root = K.extend.D.cuspVertex i)
    (u : ∀ D : K.Completion, (K.selected D).Supported)
    (M : Placement K P) {q : List ℝ} {B : Tests (retained K P)}
    (hB : DisjointEvent (retained K P) q B) :
    actual U.surface (graft w R (link K P M) B) = ∫⁻ t in Ioo 0 R,
      actual (move K U P (LengthView.one.put t)).surface B * ENNReal.ofReal t ∂Leading.ray :=
  graft_mass (changeCut K U) P ((U.mask _).mp hi) ((U.mask _).mp hj)
    (change_ends U h) hR hc (change_support K U u) M B (regular hB).1 (regular hB).2

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
