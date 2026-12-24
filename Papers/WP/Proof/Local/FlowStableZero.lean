import Papers.WP.Proof.Local.FlowStableVisit

/-! Zero-one law for positive-measure recurrence of frames. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.Local.ConformalWitness.Hopf

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight

attribute [local instance] stableHaar stableRight

/-- Fubini gives the forward inclusion for almost every shear. Writing any
    parameter as a sum of two such parameters gives the full family. -/
private theorem dn_visit_forward (Γ : SurfaceGroup) (r : ℝ) :
    ∀ᵐ x ∂modelFrameHaar, frameProjection Γ x ∈ visitLocus Γ →
      frameProjection Γ (x * dn r) ∈ visitLocus Γ := by
  let S := frameProjection Γ ⁻¹' visitLocus Γ
  have hS : MeasurableSet S :=
    (measurableSet_visitLocus Γ).preimage (continuous_frameProjection Γ).measurable
  have hscale (n : ℕ) (t : ℝ) :
      dn (t * Real.exp (-(n : ℝ))) * motion (n * 1) = motion (n * 1) * dn t := by
    rw [dn_motion, mul_one, mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _),
      mul_one]
  have ha : ∀ᵐ x ∂modelFrameHaar, ∀ᵐ t : ℝ ∂volume, x ∈ S → x * dn t ∈ S := by
    filter_upwards [(frameRecurs Γ 1).ae_mem continuous_dn dn_add hscale
      (measurableSet_visitLocus Γ) (motion_preserves_visitLocus Γ)] with x hx
    by_cases hmem : x ∈ S
    · exact (hx ((mem_visitLocus_iff Γ x).mp hmem) hmem).mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ h => (hmem h).elim
  have hm : MeasurableSet {p : PSL2 × ℝ | p.1 ∈ S → p.1 * dn p.2 ∈ S} := by
    simp only [imp_iff_not_or]
    exact (hS.compl.preimage measurable_fst).union (hS.preimage
      (measurable_fst.mul (continuous_dn.measurable.comp measurable_snd)))
  have hf : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂modelFrameHaar, x ∈ S → x * dn t ∈ S :=
    (Measure.ae_ae_comm hm).mp ha
  obtain ⟨t, h₁, h₂⟩ := (hf.and ((volume.measurePreserving_sub_left r).quasiMeasurePreserving.ae
    hf)).exists
  filter_upwards [h₁, (eventually_mul_right_iff modelFrameHaar (dn t)).mpr h₂] with x hx hy h
  have hh := hy (hx h)
  rw [mul_assoc, ← dn_add, show t + (r - t) = r by ring] at hh
  exact hh

theorem dn_preserves_visitLocus (Γ : SurfaceGroup) (t : ℝ) :
    FrameFixed Γ (visitLocus Γ) (dn t) := by
  filter_upwards [dn_visit_forward Γ t,
    (eventually_mul_right_iff modelFrameHaar (dn t)).mpr (dn_visit_forward Γ (-t))]
    with x hx hy
  rw [mul_assoc, ← dn_add, add_neg_cancel, dn_zero, mul_one] at hy
  exact ⟨hy, hx⟩

/-- Positive Haar mass of frames admitting infinitely many forward visits
    modulo the deck action implies almost sure forward visits. -/
theorem visits_ae_of_ne_zero (Γ : SurfaceGroup)
    (h : modelFrameHaar {x | ∃ K : Set PSL2, IsCompact K ∧
      ∃ᶠ n : ℕ in atTop, ∃ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion n ∈ K} ≠ 0) :
    ∀ᵐ x ∂modelFrameHaar, ∃ K : Set PSL2, IsCompact K ∧
      ∃ᶠ n : ℕ in atTop, ∃ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion n ∈ K := by
  have hf := frame_fixed_all (up_preserves_visitLocus Γ) (dn_preserves_visitLocus Γ)
    (motion_preserves_visitLocus Γ)
  have hs := frame_const_of_fixed (measurableSet_visitLocus Γ) hf
  rcases eventuallyEmptyOrUniv_iff.mp hs with ha | ha
  · have hp := (frame_ae_iff Γ).mp ha
    simpa only [mem_visitLocus_iff, returningFrames, mem_ofPred_eq, mul_one] using hp
  apply False.elim
  apply h
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hp := (frame_ae_iff Γ).mp ha
  simpa only [mem_visitLocus_iff, returningFrames, mem_ofPred_eq, mul_one] using hp

theorem nativeGeodesicFlowErgodic_of_visits_ne_zero (Γ : SurfaceGroup)
    (h : modelFrameHaar {x | ∃ K : Set PSL2, IsCompact K ∧
      ∃ᶠ n : ℕ in atTop, ∃ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion n ∈ K} ≠ 0) :
    nativeGeodesicFlowErgodic Γ :=
  nativeGeodesicFlowErgodic_of_visits Γ (visits_ae_of_ne_zero Γ h)

end WP.V5.Local.ConformalWitness.Hopf
