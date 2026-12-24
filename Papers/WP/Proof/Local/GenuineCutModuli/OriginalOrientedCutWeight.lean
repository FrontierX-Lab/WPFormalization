import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutOrientationMeasuredFactor
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutMeasurableSection
import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredSubgroupOrbitWeight

/-! The original ordered cut cover integrates by a normalized oriented
stabilizer weight with its literal original finite orientation index. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n r : ℕ} {hg : WP.Stable g n}
  (W₀ : ClassicalWPSource B) (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (a : Fin r → PSLAxis S.reference.val) (ha : IsSimpleCut S.reference.val a)

local notation "X" => MarkedClass S.referencePeripheral
local notation "K" => MappingClass S.referencePeripheral S.markingGroup
local notation "b" => fun i => (a i).deck
local notation "J" => referenceOrderedTupleStabilizer S.markingGroup b
local notation "T" => referenceOrderedOrientedStabilizer S.markingGroup a
local notation "π" => markedToReferenceOrderedCutCover S b
local notation "μ" => markedFNMeasure S.fn
local notation "ν" => referenceOrderedCutWP S b
local notation "κ" => prescribedNativeTuple S.reference.val l a
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.reference.val l a ha
local notation "D₀" => cutData l.group κ (hκ).1 (hκ).2.1 (hκ).2.2
  (actual_reference_native_finite_area S.reference l) (peripheralCuspClassEquiv S.reference.val l S.referencePeripheral)

local instance originalOrientedCutWeightAction : MulAction K X := S.markingAction.action

include W₀ in
/-- A single normalized weight on the actual oriented cut stabilizer
gives the exact original integral of every Borel ordered-cover test. -/
theorem exists_original_oriented_cut_weight (D : MulticurveCutData n r)
    (hD : (D₀).Isomorphism D) :
    ∃ v : X → ℝ≥0∞, Measurable v ∧ (∀ x, (∑' h : T, v (h • x)) = 1) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        (∫⁻ z, f z ∂ν) =
          (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ * ∫⁻ x, f (π x)*v x ∂μ := by
  let : Countable K := S.sourceMarkingGroup_countable
  let : Countable J := Subtype.countable
  let : Finite (J ⧸ T) := Finite.of_equiv _ (referenceOrderedOrientationEquiv S.markingGroup a l).symm
  let C := referenceOrderedCutWP_charts S b
  have hπ := measurable_markedToReferenceOrderedCutCover S b
  have hOrbit := markedToReferenceOrderedCutCover_fibres S b
  obtain ⟨σ,hσ,hRight⟩ := exists_measurable_referenceOrderedCut_section S b
  have hPres (j : J) : MeasurePreserving (fun x : X => j • x) μ μ :=
    S.charts.marked_invariant j.val
  obtain ⟨w,hw,hW⟩ := exists_measurable_orbit_weight μ ν π hπ hOrbit C
  obtain ⟨v,hv,hV,hMass⟩ := exists_measurable_finiteIndexOrbit_weight T μ hPres w hw hW
  refine ⟨v,hv,hV,fun f hf => ?_⟩
  have hInvariant (j : J) (x : X) : (f ∘ π) (j • x) = (f ∘ π) x :=
    congrArg f (((hOrbit x (j • x)).mpr ⟨j,rfl⟩).symm)
  have hInt := hMass (f ∘ π) (hf.comp hπ) hInvariant
  change (∫⁻ x, f (π x)*v x ∂μ) =
    (Nat.card (J ⧸ T) : ℝ≥0∞) * ∫⁻ x, f (π x)*w x ∂μ at hInt
  have hIndex := (original_reference_cut_orientation_index W₀ S l a ha).trans hD.orientationStabilizerIndex_eq
  have hWInt := measuredOrbitCharts_lintegral_of_weight μ ν π σ hπ hσ hRight hOrbit hPres C w hw hW f hf
  rw [hInt,hIndex,← mul_assoc,ENNReal.inv_mul_cancel
    (by exact_mod_cast D.orientationStabilizerIndex_pos.ne') (ENNReal.natCast_ne_top _),one_mul]
  exact hWInt

end WP.V5.GenuineChildCut
