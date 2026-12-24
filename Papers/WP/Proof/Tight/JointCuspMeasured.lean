import Papers.WP.Proof.Tight.JointCuspAdapted
import Papers.WP.Proof.Tight.JointCuspTie

/-! Disjoint reference axes have distinct lengths at almost every
point for the original mixed-boundary WP marked measure. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspMeasured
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

open CuspChoice

section Chart

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {E : ReferencePants R P g} {L : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates E L) (B : BorderedWP.InversePrecompositionAction P L M)
  (i j : Fin (pantsDimension g n))

lemma coordinate_distinct (h : i ≠ j) :
    ∀ᵐ x : FNCoordinateSpace g n, x.1 i ≠ x.1 j := by
  have hσ : MeasurePreserving (Prod.swap : FNCoordinateSpace g n → FNCoordinateSpace g n)
      volume volume := Measure.measurePreserving_swap
  have h₂ : ∀ᵐ x : FNCoordinateSpace g n, x.2 i ≠ x.2 j := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    apply CuspTie.null i _
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_snd))
    intro x hx
    apply (Set.finite_singleton (0 : ℝ)).subset
    intro t ht
    change x.2 i = x.2 j at hx
    change x.2 i + (if i = i then t else 0) = x.2 j + (if j = i then t else 0) at ht
    simpa [hx, h.symm] using ht
  exact ae_of_ae_map hσ.measurable.aemeasurable
    (p := fun x : FNCoordinateSpace g n => x.2 i ≠ x.2 j) (by rw [hσ.map_eq]; exact h₂)

theorem chart_distinct (h : i ≠ j) : ∀ᵐ x ∂C.measure, radius C i x ≠ radius C j x := by
  let f : BorderedWP.MarkedClass P L → FNCoordinateSpace g n := Subtype.val ∘ C.chart
  have hf : Measurable f := measurable_subtype_coe.comp C.chart.measurable
  have hmap : C.measure.map f = volume.restrict (fnPositiveCone g n) := by
    rw [MeasurablePhysicalFNCoordinates.measure, Measure.map_map hf C.chart.symm.measurable]
    have he : f ∘ C.chart.symm = Subtype.val := funext fun q =>
      congrArg Subtype.val (C.chart.apply_symm_apply q)
    rw [he, positiveCoordinateMeasure_map]
  apply ae_of_ae_map hf.aemeasurable (p := fun x => x.1 i ≠ x.1 j)
  rw [hmap]
  exact ae_restrict_of_ae (coordinate_distinct i j h)

theorem translate (q : MappingClass P M) (b : Deck R.val)
    (h : q • referenceWordClass b = referenceWordClass (E.axis i).deck)
    (ρ : BorderedWP.MarkedRepresentation P L) :
    radius C i (BorderedWP.move P L B q (BorderedWP.toMarkedClass ρ)) =
      physicalLength (ρ.val.hom b) := by
  have h' : q⁻¹ • referenceWordClass (E.axis i).deck = referenceWordClass b :=
    inv_smul_eq_iff.mpr h.symm
  let _ := M.inner_normal
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective q
  have he : mappingClassOf P M a = q := ha
  rw [← he, ← map_inv, markingClassOf_referenceWordClass, referenceWordClass_eq_iff] at h'
  rw [← he, radius, BorderedWP.move, B.on_representatives, C.actualLength]
  change physicalLength (ρ.val.hom (a.val.symm (E.axis i).deck)) = _
  obtain ⟨d, hd | hd⟩ := h'
  · rw [hd, map_mul, map_mul, map_inv, physicalLength_conjugate]
    rfl
  rw [hd, map_mul, map_mul, map_inv, map_inv, physicalLength_conjugate, physicalLength_inv]
  rfl

end Chart

variable {g n : ℕ} (hs : Stable g n) (Slices : ClassicalBorderedSlices W₀)
  (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)

local notation "S₀" => (W₀).typeData g n hs
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hs
local notation "M₀" => (S₀).markingGroup
local notation "μ₀" => BorderedWP.markedFNMeasure ((N₀).family.coordinates L hL)

set_option maxHeartbeats 1400000 in
-- The chosen chart probes both lengths at the same marking.
theorem pair (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (b : Fin 2 → PSLAxis (R₀).val) (hb : IsSimpleCut (R₀).val b) :
    ∀ᵐ x ∂(μ₀), ∀ ρ : BorderedWP.MarkedRepresentation (P₀) L,
      BorderedWP.toMarkedClass ρ = x →
        physicalLength (ρ.val.hom (b 0).deck) ≠ physicalLength (ρ.val.hom (b 1).deck) := by
  obtain ⟨E, C, j, q, hC, _, hq⟩ := CuspAdapted.exists_chart hs Slices L hL l b hb
  let B := (N₀).family.action L hL
  let O := (N₀).family.charts L hL
  have h := chart_distinct C (j 0) (j 1) (j.injective.ne (by decide))
  have h' := O.marked_invariant q
  rw [hC, ← h'.map_eq] at h
  filter_upwards [ae_of_ae_map h'.measurable.aemeasurable h] with x hx
  intro ρ hρ
  rw [← hρ, translate C B (j 0) q _ (hq 0), translate C B (j 1) q _ (hq 1)] at hx
  exact hx

set_option maxHeartbeats 900000 in
-- Use the two labelled slots in a common adapted chart.
theorem disjoint (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : PSLAxis (R₀).val)
    (ha : InjOn (projection (R₀).val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection (R₀).val ∘ b.axis) (Ico 0 b.period))
    (hd : Disjoint (curveTrace a) (curveTrace b)) :
    ∀ᵐ x ∂(μ₀), ∀ ρ : BorderedWP.MarkedRepresentation (P₀) L,
      BorderedWP.toMarkedClass ρ = x →
        physicalLength (ρ.val.hom a.deck) ≠ physicalLength (ρ.val.hom b.deck) := by
  let t : Fin 2 → PSLAxis (R₀).val := ![a,b]
  have ht : IsSimpleCut (R₀).val t := by
    constructor
    · intro i
      fin_cases i
      · exact ha
      exact hb
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    exact (hij rfl).elim
  exact pair hs Slices L hL l t ht

end WP.V5.GenuineChildCut.CuspMeasured
end
