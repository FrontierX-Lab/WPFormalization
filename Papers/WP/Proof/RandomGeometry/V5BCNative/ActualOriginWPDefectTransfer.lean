import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginContactDefect

/-! Marked defect nullity transfers through the original finite-isotropy WP quotient charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ENNReal
open WP V5.Local V5.Local.FN V5.Local.WPSource V5.Local.Joint
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC

universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}
  {B : SourceBundle A hcomplete} {g n : ℕ} {hs : WP.Stable g n}

/-- The original WP measure is absolutely continuous with respect to the image of the
original marked FN measure under the full geometrically identified quotient map. -/
theorem actual_wp_absolutelyContinuous_marked_fn_quotient
    (S : ClassicalWPTypeSource B g n hs) :
    G.wpMeasure g n (fun _ => 0) ≪ ((markedFNMeasure S.fn).map S.q) := by
  let μ := G.wpMeasure g n (fun _ => 0)
  let ν := markedFNMeasure S.fn
  refine Measure.AbsolutelyContinuous.mk (fun E hE hNull => ?_)
  have hCover : (⋃ i, S.q '' S.charts.domain i) = univ := S.charts.cover
  have hR (i : ℕ) : μ (E ∩ S.q '' S.charts.domain i) = 0 := by
    have hLe : (ν.restrict (S.charts.domain i)).map S.q ≪ ν.map S.q :=
      (Measure.restrict_le_self.absolutelyContinuous).map S.q_measurable
    have hLocal := hLe hNull
    have hEq := congrArg (fun m => m E) (S.charts.measure_eq i)
    change μ.restrict (S.q '' S.charts.domain i) E =
      (((Nat.card (actualStabilizer S.referencePeripheral S.markingAction
        (S.charts.centre i)) : ℝ≥0∞))⁻¹ • ((ν.restrict (S.charts.domain i)).map S.q)) E at hEq
    rwa [Measure.restrict_apply hE,Measure.smul_apply,smul_eq_mul,hLocal,mul_zero] at hEq
  have hUnion : E = ⋃ i, E ∩ S.q '' S.charts.domain i := by
    rw [←inter_iUnion,hCover,inter_univ]
  rw [hUnion]
  exact measure_iUnion_null hR

/-- An almost-everywhere marked FN assertion descends to the original WP moduli measure
when it describes the same measurable locus in the actual full quotient. -/
theorem actual_wp_ae_of_marked_fn_coordinate_ae (S : ClassicalWPTypeSource B g n hs)
    (p : G.Moduli g n (fun _ => 0) → Prop) (hp : MeasurableSet {X | p X})
    (h : ∀ᵐ x ∂positiveCoordinateMeasure g n, p (S.q (S.fn.chart.symm x))) :
    ∀ᵐ X ∂G.wpMeasure g n (fun _ => 0), p X := by
  have hMarked : ∀ᵐ y ∂markedFNMeasure S.fn, p (S.q y) :=
    (ae_map_iff S.fn.chart.symm.continuous.measurable.aemeasurable (S.q_measurable hp)).mpr h
  have hQuot : ∀ᵐ X ∂(markedFNMeasure S.fn).map S.q, p X :=
    (ae_map_iff S.q_measurable.aemeasurable hp).mpr hMarked
  exact (actual_wp_absolutelyContinuous_marked_fn_quotient S).ae_le hQuot

/-- A countable family of exact marked defects with null zero sets can be removed before
passing to the original WP quotient. The implication identifies the same geometric locus. -/
theorem actual_wp_ae_of_countable_marked_defect_complement (S : ClassicalWPTypeSource B g n hs)
    {I : Type*} [Countable I] (defect : I → PositiveFNDomain g n → ℝ)
    (p : G.Moduli g n (fun _ => 0) → Prop) (hp : MeasurableSet {X | p X})
    (hZero : ∀ i, positiveCoordinateMeasure g n {x | defect i x = 0} = 0)
    (hOriginal : ∀ x, (∀ i, defect i x ≠ 0) → p (S.q (S.fn.chart.symm x))) :
    ∀ᵐ X ∂G.wpMeasure g n (fun _ => 0), p X := by
  apply actual_wp_ae_of_marked_fn_coordinate_ae S p hp
  have hAll : ∀ᵐ x ∂positiveCoordinateMeasure g n, ∀ i, defect i x ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    simpa only [ae_iff,not_ne_iff] using hZero i
  exact hAll.mono hOriginal

end WP.V5.Brownian.BC
