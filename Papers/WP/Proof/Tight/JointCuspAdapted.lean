import Papers.WP.Proof.Tight.JointCuspRead

/-! Any finite simple tuple can be carried by a geometric marking to
actual measurable FN slots, with the original marked measure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspAdapted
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
open Protected CuspDefect CuspShore
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

section Native

variable {R : CofiniteSurfaceGroup} {n g r : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

def diagram (P : PeripheralSystem R.val n)
    (b : Fin r → PSLAxis R.val) (hb : IsSimpleCut R.val b) : MulticurveCutData n r :=
  let hs := prescribedNativeTuple_simple_disjoint R.val l b hb
  cutData l.group (prescribedNativeTuple R.val l b) hs.1 hs.2.1 hs.2.2
    (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P)

lemma classes (E : ReferencePants R P g) (j : Fin r ↪ Fin (pantsDimension g n)) :
    (actualReferencePantsCut R l P E).classes ∘ j =
      prescribedNativeTuple R.val l (E.axis ∘ j) := by
  funext i
  apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective l.group
  simp only [Function.comp_apply, (actualReferencePantsCut R l P E).class_eq,
    prescribedNativeTuple, Classes.trace_classOf]
  rfl

lemma simple (E : ReferencePants R P g) (j : Fin r ↪ Fin (pantsDimension g n)) :
    IsSimpleCut R.val (E.axis ∘ j) :=
  ⟨fun i => E.simple (j i), fun i k h => E.disjoint (j i) (j k) (j.injective.ne h)⟩

set_option maxHeartbeats 800000 in
-- A labelled cut is independent of the native primitive representative.
lemma diagram_eq (E : ReferencePants R P g) (j : Fin r ↪ Fin (pantsDimension g n)) :
    let T := actualReferencePantsCut R l P E
    diagram l P (E.axis ∘ j) (simple E j) =
      cutData l.group (T.classes ∘ j) (T.injective.comp j.injective)
        (fun r => T.simple (j r)) (fun r s h => T.disjoint (j r) (j s) (j.injective.ne h))
        (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P) := by
  intro T
  unfold diagram
  generalize_proofs
  congr 1

end Native

variable {g n r : ℕ} (hs : Stable g n) (Slices : ClassicalBorderedSlices W₀)
  (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)

local notation "S₀" => (W₀).typeData g n hs
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hs
local notation "M₀" => (S₀).markingGroup

set_option maxHeartbeats 3000000 in
-- The measured chart realizes all requested cuffs simultaneously.
set_option maxRecDepth 6400 in
-- The chosen length face may contain zero lengths.
theorem exists_chart (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (b : Fin r → PSLAxis (R₀).val) (hb : IsSimpleCut (R₀).val b) :
    ∃ (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E L)
      (j : Fin r ↪ Fin (pantsDimension g n)) (q : MappingClass (P₀) (M₀)),
      C.measure = BorderedWP.markedFNMeasure ((N₀).family.coordinates L hL) ∧
      Nonempty ((diagram l (P₀) (E.axis ∘ j) (simple E j)).Isomorphism
        (diagram l (P₀) b hb)) ∧
      ∀ i, q • referenceWordClass (b i).deck = referenceWordClass (E.axis (j i)).deck := by
  let S := (S₀)
  let R := S.reference
  let P := S.referencePeripheral
  let D := diagram l P b hb
  let H := prescribedNativeTuple_simple_disjoint R.val l b hb
  let κ := prescribedNativeTuple R.val l b
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have st (c : Fin D.components) : Stable (D.genus c) (D.boundaryCount c) :=
    native_marked_vertex_stable l.group κ H.1 H.2.1 H.2.2 hf β c
  have hConn : D.ConnectedWithin Finset.univ :=
    cut_connected l.group κ H.1 H.2.1 H.2.2 hf β
  have hg := actual_reference_geometricGenus R l hf P S.pants
  have hEuler := cut_euler l.group κ H.1 H.2.1 H.2.2 hf β
  rw [CompleteFiniteType.completeBorderedGeometry_genus, hg] at hEuler
  obtain ⟨E, _, hRank, e, _, hMeasure, _, hNative⟩ :=
    exists_positive_adapted_reference_with_inherited_cuffs (W₀) Slices hs D st l hConn hEuler
  let edgeRank (c : Fin D.components) := pantsDimension (D.genus c) (D.boundaryCount c)
  let j := ((D.refineKeepEdges (k := edgeRank)).trans (finCongr hRank).toEmbedding).trans
    e.symm.toEmbedding
  obtain ⟨C, hC⟩ := hMeasure L hL
  obtain ⟨A, _, _, _⟩ := hNative
  have hA : Nonempty ((diagram l P (E.axis ∘ j) (simple E j)).Isomorphism D) := by
    rw [diagram_eq]
    exact ⟨A⟩
  obtain ⟨I⟩ := hA
  have hR (v : Fin D.components) :
      ∃ (T : CofiniteSurfaceGroup) (Q : PeripheralSystem T.val (D.boundaryCount v)),
        Nonempty (ReferencePants T Q (D.genus v)) :=
    ⟨_, _, ⟨actualWPPants _ _ (st v)⟩⟩
  obtain ⟨q, hq⟩ :=
    original_reference_tuples_same_orbit_of_native_cut_isomorphism_with_reference_pants
      R P l b (E.axis ∘ j) hb (simple E j) (M₀) I.symm hR
  exact ⟨E, C, j, q, hC, ⟨I⟩, hq⟩

end WP.V5.GenuineChildCut.CuspAdapted
end
