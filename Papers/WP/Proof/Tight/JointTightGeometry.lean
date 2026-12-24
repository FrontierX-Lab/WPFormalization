import Papers.WP.Proof.Tight.JointTightCensus
import Papers.WP.Proof.External.TightGeodesicBorelModel

/-! The full primitive and nonprimitive tight-geodesic input on the same WP
moduli. The cusp catalogue uses the measurable marking chosen on each
quotient, so its projection is the identity and all masks are static. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightGeometry
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces

local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)
open TightWords
open scoped _root_.Classical

set_option maxHeartbeats 1500000 in
-- All fields use the same cohomological comparison and the same actual marking section.
def geodesics : TightGeodesicGeometry jointGeometry jointTightRegions (H₀) where
  Geodesic _ _ _ _ _ X := TightCensus.Geodesic X
  length := fun {g p k L K X} c => TightWords.length (marking g (p+k) (Fin.append L K) X) c.val
  length_pos := fun c => c.property
  primitive := fun c => Primitive c.val
  simple := fun {g p k _ _ X} c =>
    Simple (actualWPPeripheral g (p+k) (wpSlice_admissible X).1) c.val
  simple_primitive := fun _ h => TightWords.simple_primitive h
  disjoint := fun {g p k _ _ X} c d =>
    Apart (actualWPPeripheral g (p+k) (wpSlice_admissible X).1) c.val d.val
  simpleCycle := fun _ h => h.choose
  cap := fun {g p k _ _ X} c =>
    cappedWord (p := p) (k := k) (actualWPPeripheral g (p+k) (wpSlice_admissible X).1) c.val
  simpleCycle_length := by
    intro g p k L K X c hc
    exact (TightWords.cycle_length (marking g (p+k) (Fin.append L K) X) hc.choose).trans
      (congrArg (TightWords.length (marking g (p+k) (Fin.append L K) X)) hc.choose_spec)
  simpleCycle_cap := by
    intro g p k L K X c hc
    exact congrArg (cappedWord (p := p) (k := k)
      (actualWPPeripheral g (p+k) (wpSlice_admissible X).1)) hc.choose_spec
  simpleCycle_injective := by
    intro g p k L K X a b ha hb he
    exact Subtype.ext (ha.choose_spec.symm.trans
      ((congrArg Subtype.val he).trans hb.choose_spec))
  shortPrimitive := fun {g p k L K} X b =>
    (TightWords.finite (marking g (p+k) (Fin.append L K) X) b).toFinset
  mem_shortPrimitive := by
    intro g p k L K X b c
    exact Set.Finite.mem_toFinset _
  cuspPrimitiveEquiv := fun _ _ X => (TightCensus.identify X).choose
  cuspPrimitive_length := fun _ _ X c => ((TightCensus.identify X).choose_spec c).1
  cuspPrimitive_simple := fun _ _ X c => ((TightCensus.identify X).choose_spec c).2

theorem cusp_labels {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (q : MarkedClass P L) (hL : L = fun _ => 0)
    (w : ReferenceUnorientedWord R) :
    Axial w ↔ 0 < TightWords.length q w := by
  subst L
  exact (TightWords.cusp q w).symm

variable (g n : ℕ) (hg : 2 ≤ g)

include hg in
theorem stable : Stable g (0+n) := by unfold Stable; omega

local notation "Z₀" => TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "P₀" => actualWPPeripheral g (0+n) (stable g n hg)
local notation "R₀" => actualWPReference g (0+n) (stable g n hg)
local notation "G₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0)

def Labels := {w : ReferenceUnorientedWord (R₀) // Axial w}

theorem countable : Countable (Labels g n hg) := by
  let _ : Countable (Deck (R₀).val) := inferInstance
  let _ : Countable (ReferenceUnorientedWord (R₀)) :=
    (show Surjective (referenceUnorientedWord (R := R₀)) from Quot.mk_surjective).countable
  unfold Labels
  infer_instance

def labelEquiv (X : Z₀) : Labels g n hg ≃ (G₀) X :=
  Equiv.subtypeEquivRight (cusp_labels (marking g (0+n) (L₀) X) (append_zero_lengths 0 n))

set_option maxHeartbeats 1300000 in
-- The chosen section gives a single countable label set on the entire quotient slice.
def borel : TightGeodesicBorelModel.{0, 0, 0, 0} jointGeometry jointTightRegions (H₀)
    geodesics g n hg where
  Marked := Z₀
  forget := id
  forget_surjective := surjective_id
  forget_measurable := measurable_id
  measurableSet_descend := fun _ h => h
  Label := Labels g n hg
  labelCountable := countable g n hg
  labelEquiv := labelEquiv g n hg
  primitiveLabel := fun a => Primitive a.val
  simpleLabel := fun a => Simple (P₀) a.val
  nonnullLabel := fun a =>
    cappedWord (p := 0) (k := n) (P₀) a.val ≠ Quot.mk (fillRelation (p := 0) (k := n) (P₀)) 1
  sameCapLabel := fun a b =>
    cappedWord (p := 0) (k := n) (P₀) a.val = cappedWord (p := 0) (k := n) (P₀) b.val
  disjointLabel := fun a b => Apart (P₀) a.val b.val
  primitive_iff := fun _ _ => Iff.rfl
  simple_iff := fun _ _ => Iff.rfl
  nonnull_iff := fun _ _ => Iff.rfl
  sameCap_iff := fun _ _ _ => Iff.rfl
  disjoint_iff := fun _ _ _ => Iff.rfl
  length_measurable := by
    intro a
    have hL : ∀ i, 0 ≤ (L₀) i := by rw [append_zero_lengths]; exact fun _ => le_rfl
    exact (TightWords.measurable_length a.val).comp
      (exists_marking g (0+n) (stable g n hg) (L₀) hL).choose_spec.1

end WP.V5.GenuineChildCut.TightGeometry
end
