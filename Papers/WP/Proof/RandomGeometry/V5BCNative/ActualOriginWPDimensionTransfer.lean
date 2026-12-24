import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWPNullQuotient
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPhysicalTwistMeasure
import Math.Analysis.LowerDimensionalMeasureImage
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod

/-! Countably many differentiable lower-dimensional readouts in the original
Fenchel–Nielsen ambient space transfer to the actual WP quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.Statements
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC

universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}
  {g n : ℕ} {hs : WP.Stable g n}

/-- The original genus-zero FN chart has the exact real ambient dimension. -/
theorem actual_genus_zero_fn_coordinate_finrank (n : ℕ) :
    Module.finrank ℝ (FNCoordinateSpace 0 n) = 2 * (n - 3) := by
  change Module.finrank ℝ ((Fin (pantsDimension 0 n) → ℝ) × (Fin (pantsDimension 0 n) → ℝ)) = _
  rw [Module.finrank_prod,Module.finrank_fin_fun]
  simp [pantsDimension,two_mul]

/-- If every marked exception is in a countable family of differentiable
images of lower dimension in the original FN chart, its original WP
quotient locus is null. No measurability assumption on the exception is needed. -/
theorem actual_wp_ae_outside_countable_lower_dimensional_fn_images
    (S : ClassicalWPTypeSource B g n hs) (F : ClassicalFNCoordinates S.pants)
    (p : G.Moduli g n (fun _ => 0) → Prop)
    {ι : Type*} [Countable ι] (d : ι → ℕ)
    (U : ∀ i, Set (Fin (d i) → ℝ)) (f : ∀ i, (Fin (d i) → ℝ) → FNCoordinateSpace g n)
    (hDiff : ∀ i, DifferentiableOn ℝ (f i) (U i))
    (hDim : ∀ i, d i < Module.finrank ℝ (FNCoordinateSpace g n))
    (hCover : ∀ x, ¬ p (S.q x) → ∃ i, (F.chart x).val ∈ f i '' U i) :
    ∀ᵐ y ∂G.wpMeasure g n (fun _ => 0), p y := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (Fin (pantsDimension g n) → ℝ)) :=
    isAddHaarMeasure_volume_pi _
  let _ : Measure.IsAddHaarMeasure (volume : Measure (FNCoordinateSpace g n)) := by
    change Measure.IsAddHaarMeasure (Measure.prod volume volume)
    infer_instance
  let E := ⋃ i, f i '' U i
  have hI (i : ι) : (volume : Measure (FNCoordinateSpace g n)) (f i '' U i) = 0 :=
    WP.measure_image_eq_zero_of_differentiableOn_of_finrank_lt (hDiff i)
      (by rw [Module.finrank_fin_fun]; exact hDim i) volume volume
      Measure.AbsolutelyContinuous.rfl
  have hE : (volume : Measure (FNCoordinateSpace g n)) E = 0 := measure_iUnion_null hI
  let L := (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n) ⁻¹' E
  have hM : MeasurableEmbedding (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n) :=
    MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet
  have hL : positiveCoordinateMeasure g n L = 0 := by
    rw [←hM.map_apply (positiveCoordinateMeasure g n) E,positiveCoordinateMeasure_map]
    have hR : (volume : Measure (FNCoordinateSpace g n)).restrict
        (fnPositiveCone g n) ≤ volume := Measure.restrict_le_self
    exact le_antisymm ((hR E).trans_eq hE) (by positivity)
  apply actual_wp_ae_of_marked_fn_quotient_ae S p
  apply ae_iff.mpr
  rw [actual_marked_fn_measure_independent_twist_origin S.fn F,markedFNMeasure,
    F.chart.symm.measurableEmbedding.map_apply]
  apply measure_mono_null _ hL
  intro x hx
  have hX : ¬ p (S.q (F.chart.symm x)) := hx
  obtain ⟨i,hi⟩ := hCover (F.chart.symm x) hX
  rw [F.chart.apply_symm_apply] at hi
  exact mem_iUnion.mpr ⟨i,hi⟩

end WP.V5.Brownian.BC
