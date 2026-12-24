import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCone.PrefixCone

noncomputable section
namespace WP.V5.Brownian.BC.RootCone
open Common Common.Followup MeasureTheory Set
open scoped ENNReal

def angleBoundary (φ : ℝ) : Set (ℝ × ℝ) := {ab | ab.1+ab.2 = φ}
def stepBoundary (φ : ℝ) : Set SpineStep := {s | finiteType s+continuationType s = φ}
def closedStepCone (φ : ℝ) : Set SpineStep := {s | φ ≤ finiteType s+continuationType s}

theorem measurableSet_angleBoundary (φ : ℝ) : MeasurableSet (angleBoundary φ) :=
  measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const

theorem measurableSet_stepBoundary (φ : ℝ) : MeasurableSet (stepBoundary φ) :=
  measurableSet_eq_fun (measurable_snd.fst.fst.add measurable_snd.fst.snd) measurable_const

theorem volume_angleBoundary (φ : ℝ) : volume (angleBoundary φ) = 0 := by
  change ((volume : Measure ℝ).prod volume) (angleBoundary φ) = 0
  rw [Measure.prod_apply (measurableSet_angleBoundary φ)]
  calc
    _ = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂volume := by
      apply lintegral_congr
      intro a
      have he : Prod.mk a ⁻¹' angleBoundary φ = {φ-a} := by
        ext b
        change (a+b=φ) ↔ b=φ-a
        constructor <;> intro h <;> linarith
      rw [he,measure_singleton]
    _ = 0 := lintegral_zero

theorem splitAngleMeasure_boundary_zero (θ φ : ℝ) :
    splitAngleMeasure θ (angleBoundary φ) = 0 :=
  (withDensity_absolutelyContinuous volume _) (volume_angleBoundary φ)

theorem attached_boundary_zero (θ φ : ℝ) :
    ((splitAngleMeasure θ).bind (fun ab =>
      (criticalTreeMeasure ab.1).map (fun t => (ab,t)))) (Prod.fst ⁻¹' angleBoundary φ) = 0 := by
  have hB : MeasurableSet (Prod.fst ⁻¹' angleBoundary φ : Set ((ℝ × ℝ) × FiniteTree)) :=
    (measurableSet_angleBoundary φ).preimage measurable_fst
  rw [Measure.bind_apply hB measurable_attachSideTree.aemeasurable]
  have hae : ∀ᵐ ab ∂splitAngleMeasure θ, ab ∉ angleBoundary φ := by
    rw [ae_iff]
    have he : {ab : ℝ × ℝ | ¬ ab ∉ angleBoundary φ} = angleBoundary φ := by
      ext ab
      simp only [mem_ofPred_eq,not_not]
    rw [he]
    exact splitAngleMeasure_boundary_zero θ φ
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hae] with ab hab
  have hm : Measurable (fun t : FiniteTree => (ab,t)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm hB]
  have he : (fun t : FiniteTree => (ab,t)) ⁻¹' (Prod.fst ⁻¹' angleBoundary φ) = ∅ := by
    ext t
    change ab ∈ angleBoundary φ ↔ False
    simp only [hab]
  rw [he,measure_empty]
  rfl

theorem spineStepMeasure_boundary_zero (θ φ : ℝ) : spineStepMeasure θ (stepBoundary φ) = 0 := by
  rw [spineStepMeasure,countBool_prod_eq_sum,Measure.sum_apply _ (measurableSet_stepBoundary φ)]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  rw [Measure.map_apply measurable_prodMk_left (measurableSet_stepBoundary φ)]
  exact attached_boundary_zero θ φ

/-- The actual nonobtuse cut uses a CLOSED half-angle. The equality face
is proved null on the SAME full measure; it is not dropped by convention. -/
theorem spineStepMeasure_restrict_closed_cone (θ φ : SpineType) (hθφ : θ.val ≤ φ.val) :
    (spineStepMeasure θ.val).restrict (closedStepCone φ.val) =
      coneFactor θ.val φ.val • spineStepMeasure φ.val := by
  have hae : ∀ᵐ s ∂spineStepMeasure θ.val, s ∉ stepBoundary φ.val := by
    rw [ae_iff]
    have he : {s : SpineStep | ¬ s ∉ stepBoundary φ.val} = stepBoundary φ.val := by
      ext s
      simp only [mem_ofPred_eq,not_not]
    rw [he]
    exact spineStepMeasure_boundary_zero θ.val φ.val
  have he : closedStepCone φ.val =ᵐ[spineStepMeasure θ.val] stepCone φ.val := by
    filter_upwards [hae] with s hs
    change (φ.val ≤ finiteType s+continuationType s) = (φ.val < finiteType s+continuationType s)
    apply propext
    change finiteType s+continuationType s ≠ φ.val at hs
    constructor
    · intro hle
      exact lt_of_le_of_ne hle hs.symm
    · exact le_of_lt
  rw [Measure.restrict_congr_set he]
  exact spineStepMeasure_restrict_cone θ φ hθφ


theorem measurableSet_closedStepCone (φ : ℝ) : MeasurableSet (closedStepCone φ) :=
  measurableSet_le measurable_const (measurable_snd.fst.fst.add measurable_snd.fst.snd)

/-- Closed-cut version of the exact full-cylinder law, including all future
side trees. This supplies the actual pi/2 child cylinders when theta≤pi/2. -/
theorem prefixMeasure_restrict_closed_root_cone (h : ℕ) (θ φ : SpineType)
    (hθφ : θ.val ≤ φ.val) :
    (prefixMeasure (h+1) θ.val).restrict {p | p 0 ∈ closedStepCone φ.val} =
      coneFactor θ.val φ.val • prefixMeasure (h+1) φ.val := by
  rw [prefix_succ_kernel,prefix_bind_restrict_head h θ.val (closedStepCone φ.val)
      (measurableSet_closedStepCone φ.val),spineStepMeasure_restrict_closed_cone θ φ hθφ,
    Measure.bind_smul _ _
      (WP.V5.Brownian.TerminalDictionary.appendPrefixKernel h
        (WP.V5.Brownian.TerminalDictionary.orderedPrefixKernel h)).measurable.aemeasurable,
    ← prefix_succ_kernel]

theorem spineStep_closed_root_conditioning (θ φ : SpineType) (hθφ : θ.val ≤ φ.val) :
    (coneFactor θ.val φ.val)⁻¹ •
      (spineStepMeasure θ.val).restrict (closedStepCone φ.val) = spineStepMeasure φ.val := by
  rw [spineStepMeasure_restrict_closed_cone θ φ hθφ,smul_smul,
    ENNReal.inv_mul_cancel (coneFactor_pos θ φ).ne' (by exact ENNReal.ofReal_ne_top),one_smul]

theorem prefixMeasure_closed_root_conditioning (h : ℕ) (θ φ : SpineType)
    (hθφ : θ.val ≤ φ.val) :
    (coneFactor θ.val φ.val)⁻¹ •
      (prefixMeasure (h+1) θ.val).restrict {p | p 0 ∈ closedStepCone φ.val} =
        prefixMeasure (h+1) φ.val := by
  rw [prefixMeasure_restrict_closed_root_cone h θ φ hθφ,smul_smul,
    ENNReal.inv_mul_cancel (coneFactor_pos θ φ).ne' (by exact ENNReal.ofReal_ne_top),one_smul]

end WP.V5.Brownian.BC.RootCone
