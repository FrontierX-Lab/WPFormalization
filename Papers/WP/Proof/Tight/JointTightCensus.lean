import Papers.WP.Proof.Tight.JointTightClasses

/-! Identify the full primitive catalogue on the actual WP fibre,
including nonsimple classes. A change of index deals with 0 + n. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightCensus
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
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g n k : ℕ} (hg : Stable g n) (Slices : ClassicalBorderedSlices W₀)
    (D : MulticurveCutData n k) (hs : ∀ c, Stable (D.genus c) (degree D c))

local notation "S₀" => (W₀).typeData g n hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hg
local notation "A₀" => fun _ : Fin n => (0 : ℝ)
local notation "hA₀" => (fun _ : Fin n => (le_refl (0 : ℝ)))
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) (hA₀)
local notation "ν₀" => (N₀).family.measure (A₀) (hA₀)
local notation "π₀" => forgetMarking (P₀) (A₀)
local notation "K₀" c:max => (W₀).typeData _ _ (TightChildPieces.stable D hs c)
local notation "Q₀" c:max => (K₀ c).referencePeripheral

open TightMark

open WP.V5.Stage1.TrueCutRecording WP.V5.SourceCuspLabels
local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)
local notation "U₀" => actualWPAmbientRealizationOfCohomologicalComparison (I₀) (h₀)
local notation "hU" => actual_wp_ambient_complete_of_cohomological_comparison (I₀) (h₀)
local notation "G₀" => actual_wp_source_bundle_of_cohomological_comparison (I₀) (h₀)
local notation "Y₀" => actualWPModuli g n (A₀)

open TightWords TightClasses

def Comparison (q : X₀) (Y : Y₀) : Prop :=
  ∃ e : Catalogue q ≃ (H₀).Primitive g n Y, ∀ c,
    (H₀).length (e c) = TightWords.length q c.val.val ∧
    ((H₀).simple (e c) ↔ TightWords.Simple (P₀) c.val.val)

set_option maxHeartbeats 2400000 in
-- Identify the two complete marked WP slices and the ambient curve model.
set_option maxRecDepth 6200 in
-- The lifted deck group is literally the universal-cover group of the ambient source.
theorem comparison_of_mark (ρ : MarkedRepresentation (P₀) (A₀))
    (Y : Y₀) (hY : (S₀).moduli (FN.toUnmarkedClass
      ⟨ρ.val, ((actualZeroSliceIdentification (P₀)).admissible_iff ρ.val).mp ρ.property⟩) = Y) :
    Comparison hg (toMarkedClass ρ) Y := by
  subst Y
  let τ : FN.MarkedRepresentation (P₀) := ⟨ρ.val,
    ((actualZeroSliceIdentification (P₀)).admissible_iff ρ.val).mp ρ.property⟩
  let Y := (S₀).moduli (FN.toUnmarkedClass τ)
  let B := (U₀).model g n Y
  let Λ := (G₀).group g n hg Y
  let m := chosenSourceLift B.surface
  let _ : DiscreteTopology m.group := source_lift_discrete B.surface m
  let _ : IsCancelSMul m.group ℍ := source_lift_free B.surface m
  obtain ⟨T, f, F, _, hRead, hAct, hAx, _⟩ :=
    exists_original_ambient_deck_marking (U₀) (hU) W₀ hg τ
  have hp (d : Deck (R₀).val) :
      TightWords.length (toMarkedClass ρ) (referenceUnorientedWord d) =
        physicalLength (f d : PSL2) := by
    rw [TightWords.physical, hRead, physicalLength_conjugate]
  obtain ⟨e, he⟩ := enumerate (toMarkedClass ρ) Λ m f hp
  let t := primitiveEquiv B.surface (hU g n Y) B.curves m
  refine ⟨(t.trans e).symm, ?_⟩
  intro c
  obtain ⟨a, rfl⟩ := (t.trans e).surjective c
  change B.curves.length ((t.trans e).symm ((t.trans e) a)) =
    TightWords.length (toMarkedClass ρ) (e (t a)).val.val ∧
    (ShortFillingGeometry.SimpleTrace B ((t.trans e).symm ((t.trans e) a)) ↔
      TightWords.Simple (P₀) (e (t a)).val.val)
  rw [(t.trans e).symm_apply_apply a, he (t a)]
  refine ⟨?_, ?_⟩
  · rw [label_length (toMarkedClass ρ) Λ m f hp]
    exact (primitiveEquiv_length B.surface (hU g n Y) B.curves m a).symm
  exact (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simpleTrace_iff B (hU g n Y) m a).trans
    (simple_iff (toMarkedClass ρ) Λ m f hp F hAct hAx (t a))

set_option maxHeartbeats 1000000 in
-- The measurable section is a representative of this very WP point.
theorem comparison (Y : Y₀) : Comparison hg (marking g n (A₀) Y) Y := by
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (marking g n (A₀) Y)
  have he : toMarkedClass ρ = marking g n (A₀) Y := hρ
  rw [← he]
  apply comparison_of_mark
  let e := actualWPStableModuliEquiv g n (A₀) hg (hA₀)
  let z := (actualZeroSliceIdentification (P₀)).moduli.toMeasurableEquiv
  have hy : toModuli ρ = e Y := by
    change (π₀) (toMarkedClass ρ) = e Y
    rw [he]
    exact (exists_marking g n hg (A₀) (hA₀)).choose_spec.2 Y
  rw [← (actualZeroSliceIdentification (P₀)).moduli_rep ρ, hy]
  exact (e.trans z).symm_apply_apply Y

abbrev Geodesic {g n : ℕ} {L : Fin n → ℝ} (X : actualWPModuli g n L) :=
  Curves (marking g n L X)

abbrev Base {g n : ℕ} {L : Fin n → ℝ} (X : actualWPModuli g n L) :=
  {a : Geodesic X // Primitive a.val}

def Size {g n : ℕ} {L : Fin n → ℝ} (X : actualWPModuli g n L) (a : Base X) : ℝ :=
  TightWords.length (marking g n L X) a.val.val

def IsSimple {g n : ℕ} {L : Fin n → ℝ} (X : actualWPModuli g n L) (a : Base X) : Prop :=
  TightWords.Simple (actualWPPeripheral g n (wpSlice_admissible X).1) a.val.val

theorem changeIndex {m : ℕ} (L : Fin m → ℝ) (X : actualWPModuli g m L) (Y : Y₀)
    (h : (⟨m, L⟩ : Σ i : ℕ, Fin i → ℝ) = ⟨n, A₀⟩) (he : HEq Y X) :
    ∃ e : Base X ≃ Base Y, ∀ a, Size Y (e a) = Size X a ∧ (IsSimple Y (e a) ↔ IsSimple X a) := by
  have hm : m = n := congrArg Sigma.fst h
  subst m
  have hL : L = (A₀) := eq_of_heq (Sigma.mk.inj h).2
  subst L
  have hY := eq_of_heq he
  subst X
  exact ⟨Equiv.refl _, fun _ => ⟨rfl, Iff.rfl⟩⟩

theorem identify (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)) :
    ∃ e : Base X ≃ (H₀).Primitive g n (tightCuspSurface jointGeometry X),
      ∀ a, (H₀).length (e a) = Size X a ∧ ((H₀).simple (e a) ↔ IsSimple X a) := by
  let Y := tightCuspSurface jointGeometry X
  have h : HEq Y X := by
    unfold Y
    rw [← tightCuspMeasurableEquiv_apply]
    exact indexMeasurableEquiv_apply_HEq
      (fun i : Σ k : ℕ, Fin k → ℝ => jointGeometry.Moduli g i.1 i.2) (tightCuspIndex_eq n) X
  obtain ⟨e, he⟩ := changeIndex _ X Y (tightCuspIndex_eq n) h
  obtain ⟨t, ht⟩ := comparison (wpSlice_admissible Y).1 Y
  exact ⟨e.trans t, fun a =>
    ⟨(ht (e a)).1.trans (he a).1, (ht (e a)).2.trans (he a).2⟩⟩

end WP.V5.GenuineChildCut.TightCensus
end
