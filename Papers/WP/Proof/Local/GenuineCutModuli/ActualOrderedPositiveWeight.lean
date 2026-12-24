import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveOrbitCosets
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutWeight

/-! Unfold the marked relative orbit of an ordered multicurve with the literal orientation index. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CutTree
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {E : ReferencePants R P g} {L : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates E L) (B : BorderedWP.InversePrecompositionAction P L M)
  {r : ℕ} (j : Fin r ↪ Fin (pantsDimension g n))

local notation "X" => BorderedWP.MarkedClass P L
local notation "K" => MappingClass P M
local notation "axes" => fun e : Fin r => E.axis (j e)
local notation "words" => fun e : Fin r => (E.axis (j e)).deck
local notation "H" => referenceOrderedTupleStabilizer M words
local notation "T" => referenceOrderedOrientedStabilizer M axes
local notation "π" => BorderedWP.forgetMarking P L
local notation "len" x:max => fun e : Fin r => (C.chart x).val.1 (j e)

theorem positive_tuple_lengths_invariant (h : H) (x : X) :
    len (BorderedWP.move P _ B h.val x) = len x := by
  funext e
  let _ := M.inner_normal
  obtain ⟨f,hf⟩ := QuotientGroup.mk_surjective h.val⁻¹
  have hm : mappingClassOf P M f = h.val⁻¹ := hf
  have hi : mappingClassOf P M f⁻¹ = h.val := by rw [map_inv,hm,inv_inv]
  have hs := (markingClassOf_mem_referenceOrderedTupleStabilizer M words f).mp
    (hm.symm ▸ (H).inv_mem h.property) e
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  rw [←hi,←hx,BorderedWP.move,B.on_representatives,C.actualLength,C.actualLength]
  exact markedPhysicalLength_eq_of_signed_conjugate ρ.val hs

variable {Y : ReferencePants R P g} {F : BorderedWP.ClassicalFNCoordinates Y L}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M B ν)

set_option maxHeartbeats 1250000 in
-- Both stabilizer actions on the fixed marked quotient are unfolded in the same atlas.
include O in
theorem exists_positive_ordered_orbit_weight [Countable K]
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    ∃ (σ : BorderedWP.Moduli P L → X) (w : X → ℝ≥0∞),
      Measurable σ ∧ Function.RightInverse σ π ∧ Measurable w ∧
      (∀ x, (∑' k : T, w (BorderedWP.move P _ B k.val.val x)) = 1) ∧
      ∀ f : (Fin r → ℝ) → ℝ≥0∞, Measurable f →
        let orbit (z : BorderedWP.Moduli P L) := ∑' c : K ⧸ H,
          f (len (BorderedWP.move P _ B c.out⁻¹ (σ z)))
        Measurable orbit ∧
        (∫⁻ x, f (len x) * w x ∂BorderedWP.markedFNMeasure F) =
          (Nat.card (H ⧸ T) : ℝ≥0∞) *
            ∫⁻ z, orbit z ∂ν := by
  classical
  let _ := B.action
  let _ : Countable H := Subtype.countable
  let _ : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  let _ : Finite (H ⧸ T) := Finite.of_equiv _ (referenceOrderedOrientationEquiv M axes l).symm
  let μ := BorderedWP.markedFNMeasure F
  have A : MeasuredOrbitCharts K μ π ν := {
    domain := O.domain
    stabilizer := fun j => BorderedWP.actualStabilizer P L B (O.centre j)
    finite := O.stabilizer_finite
    measurable_domain := fun j => (O.domain_open j).measurableSet
    measurable_image := O.image_measurable
    invariant := O.invariant
    separated := O.separated
    cover := O.cover
    measure_eq := O.measure_eq }
  obtain ⟨σ,hσ,hRight⟩ := BorderedWP.exists_measurable_mixed_marked_section_of_charts P L B F O
  have hπ := BorderedWP.measurable_forgetMarking P L
  have hPres (k : K) : MeasurePreserving (fun x : X => k • x) μ μ := O.marked_invariant k
  obtain ⟨v,hv,hV,hInt⟩ := measuredOrbitCharts_exists_subgroup_weight μ ν π σ hπ hσ hRight
    B.orbit_fibres hPres A H
  obtain ⟨w,hw,hW,hMass⟩ := exists_measurable_finiteIndexOrbit_weight T μ
    (fun k => hPres k.val) v hv hV
  refine ⟨σ,w,hσ,hRight,hw,hW,?_⟩
  intro f hf
  let t : X → ℝ≥0∞ := fun x => f (len x)
  have ht : Measurable t := hf.comp (Measurable.of_eval fun e =>
    (measurable_pi_apply (j e)).comp
      (measurable_fst.comp (measurable_subtype_coe.comp C.chart.measurable)))
  have hi (k : H) (x : X) : t (k • x) = t x :=
    congrArg f (positive_tuple_lengths_invariant C B j k x)
  dsimp only
  refine ⟨Measurable.tsum (fun c : K ⧸ H => ht.comp ((hPres c.out⁻¹).measurable.comp hσ)),?_⟩
  exact (hMass t ht hi).trans (congrArg (fun u => (Nat.card (H ⧸ T) : ℝ≥0∞) * u)
    (hInt t ht hi).symm)

end WP.V5.GenuineChildCut
