import Papers.WP.Proof.Tight.JointTightInterface

/-! Geometric H.3 as an expectation of ordinary finite cardinalities.
The comparison is with every unoriented word on the original surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightFinite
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
local notation "KChild" c:max => (W₀).typeData _ _ (TightChildPieces.stable D hs c)
local notation "Q₀" c:max => (KChild c).referencePeripheral

open TightMark

open WP.V5.Stage1.TrueCutRecording WP.V5.SourceCuspLabels
local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)
local notation "U₀" => actualWPAmbientRealizationOfCohomologicalComparison (I₀) (h₀)
local notation "hU" => actual_wp_ambient_complete_of_cohomological_comparison (I₀) (h₀)
local notation "Y₀" => actualWPModuli g n (A₀)

open TightDictionary TightPattern WP.Tight.SpectrumTupleExtensions
open TightConnected TightSeparating Filter Finset
open scoped _root_.Topology

abbrev Ordered (k : ℕ) (L : ℝ) (Y : Y₀) :=
  {a : TightNative.Tuples (wpSlice_admissible Y).1 k //
    TightNative.test (marking g n (A₀) Y) L a.val}

theorem finite (k : ℕ) (L : ℝ) (Y : Y₀) : Finite (Ordered k L Y) := by
  let q := marking g n (A₀) Y
  let h := (wpSlice_admissible Y).1
  obtain ⟨f, hf⟩ := short h Y L
  let u : Short Y L → ↥((H₀).shortPrimitive Y L) := fun d =>
    ⟨d.val, ((H₀).mem_shortPrimitive Y L _).mpr d.property.2⟩
  let _ : Finite (Short Y L) := Finite.of_injective u
    (fun _ _ he => by
      have he' := congrArg Subtype.val he
      exact Subtype.ext he')
  let _ : Finite (Named h q L) := Finite.of_injective f hf
  let a : Ordered k L Y → Fin k → Named h q L := fun s i =>
    ⟨s.val.val i, TightNative.interior _ (s.property i).1.1, (s.property i).2⟩
  apply Finite.of_injective a
  intro s t he
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun he i)

def count (g n k : ℕ) (L : ℝ) (Y : TightSpace.Surface g n) : ℕ := Nat.card (Ordered k L Y)

theorem count_eq (g n k : ℕ) (L : ℝ) (Y : TightSpace.Surface g n) :
    (count g n k L Y : ℝ≥0∞) = TightNative.count g n k L Y := by
  classical
  let _ : Finite (Ordered k L Y) := finite k L Y
  let _ : Fintype (Ordered k L Y) := Fintype.ofFinite _
  let h := (wpSlice_admissible Y).1
  let q := marking g n (fun _ => 0) Y
  let S := {a : TightNative.Tuples h k | TightNative.test q L a.val}
  have he : TightNative.count g n k L Y =
      ∑' a : Ordered k L Y, TightNative.weight a.val.val L q := by
    refine (tsum_subtype_eq_of_support_subset (s := S) ?_).symm
    intro a ha
    by_contra hn
    exact ha (indicator_of_notMem (show ¬ TightNative.test q L a.val from hn) _)
  have hu (a : Ordered k L Y) : TightNative.weight a.val.val L q = 1 :=
    indicator_of_mem a.property _
  rw [he, tsum_fintype]
  simp_rw [hu]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
  rfl

theorem measurable_count (g n k : ℕ) (L : ℝ) :
    Measurable (fun Y => (count g n k L Y : ℝ≥0∞)) := by
  simp_rw [count_eq]
  exact TightNative.measurable_count g n k L

theorem rate (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∫⁻ Y, (count g n k (L / tightScale ((n : ℝ) / (g : ℝ))) Y : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal (C / (g : ℝ)) := by
  simp_rw [count_eq]
  exact TightNative.rate k L hL

theorem source_scales (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ Y, (count g n k (L / tightParameterScale (inverseY (connectedSaddle g n))) Y : ℝ≥0∞)
        ∂wpProbability jointGeometry g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ Y, (count g n k
        (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) Y : ℝ≥0∞)
          ∂wpProbability jointGeometry g n) atTop (𝓝 0)) := by
  simp_rw [count_eq]
  exact TightNative.source_scales k L hL

end WP.V5.GenuineChildCut.TightFinite
end
