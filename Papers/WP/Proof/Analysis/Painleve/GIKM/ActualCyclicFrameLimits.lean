import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameNormalization

/-! Upper and lower identity limits of the original entire spectral frames
persist after the exact rotation to the same fixed parameter. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Set Filter
open PainleveInfinityActual PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

private lemma branchRoot_cone_inv_tendsto (φ : ℝ) :
    Tendsto (fun r : ℝ => (branchRoot (spectralConeRay r φ))⁻¹) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have hs : ‖branchRoot (spectralConeRay r φ)‖ ^ 2 = r := by
    rw [← norm_pow, branchRoot_sq, spectralConeRay_norm hr]
  change (Real.sqrt r)⁻¹ = ‖(branchRoot (spectralConeRay r φ))⁻¹‖
  have he : Real.sqrt r = ‖branchRoot (spectralConeRay r φ)‖ :=
    (congrArg Real.sqrt hs.symm).trans (Real.sqrt_sq (norm_nonneg _))
  rw [norm_inv, he]

private lemma tends_one_of_spectral_error (k : ℤ) (x : ℂ) (φ : ℝ) {N : ℝ → Mat2}
    (C : ℝ) (hN : ∀ᶠ r in atTop, ‖N r -
      (1 - (branchRoot (spectralConeRay r φ))⁻¹ • (actualKapaevH k x • sigma3))‖ ≤ C * r⁻¹) :
    Tendsto N atTop (𝓝 1) := by
  let K : Mat2 := actualKapaevH k x • sigma3
  let P : ℝ → Mat2 := fun r => 1 - (branchRoot (spectralConeRay r φ))⁻¹ • K
  have hC : Tendsto (fun r : ℝ => C * r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  have hP : Tendsto P atTop (𝓝 1) := by
    have h := (branchRoot_cone_inv_tendsto φ).smul
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => K) atTop (𝓝 K))
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : Mat2)) atTop (𝓝 1)).sub h
    simpa only [P, zero_smul, sub_zero] using hh
  have hE : Tendsto (fun r => N r - P r) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hN hC
  simpa only [sub_add_cancel, zero_add] using hE.add hP

/-- The existing exact first-order estimates yield identity limits of
the original frames at each interior angle of their respective cones. -/
theorem actual_spectral_identity_limits (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * Real.pi / 5)) :
    Tendsto (fun r : ℝ => actualUpperSpectralNormalization k x (spectralConeRay r φ))
      atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ => actualLowerSpectralNormalization k x (spectralConeRay r (-φ)))
      atTop (𝓝 1) := by
  let δ := min (φ / 2) ((2 * Real.pi / 5 - φ) / 2)
  have hδ : 0 < δ := lt_min (by linarith [hφ.1]) (by linarith [hφ.2])
  have hδ' : δ < Real.pi / 5 := (min_le_left _ _).trans_lt (by linarith [hφ.2])
  have hclosed : φ ∈ Icc δ (2 * Real.pi / 5 - δ) := by
    refine ⟨(min_le_left _ _).trans (by linarith [hφ.1]), ?_⟩
    have h := min_le_right (φ / 2) ((2 * Real.pi / 5 - φ) / 2)
    change φ ≤ 2 * Real.pi / 5 - δ
    linarith [hφ.2, show δ ≤ _ from h]
  obtain ⟨C, T, _hC, _hT, h⟩ := actual_spectral_closed_cone_first_precision k hx hδ hδ'
  constructor
  · apply tends_one_of_spectral_error k x φ C
    filter_upwards [eventually_ge_atTop T] with r hr
    simpa only [Real.rpow_neg_one] using (h r hr φ hclosed).1
  · apply tends_one_of_spectral_error k x (-φ) C
    filter_upwards [eventually_ge_atTop T] with r hr
    simpa only [Real.rpow_neg_one] using (h r hr φ hclosed).2

/-- The exact lifted normalization used in comparing neighboring frames. -/
def liftedFrameNormalization (F : ℂ → Mat2) (x : ℂ) (r θ : ℝ) : Mat2 :=
  liftedSpectralGaugeInv r θ * F (spectralConeRay r θ) *
    phaseDiagonal (-liftedSpectralPhase x r θ)

/-- The original two frames, transported to the same original solution,
have the identity limits at their respective lifted shifted angles. -/
theorem actualCyclicFrame_identity_limits (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * Real.pi / 5)) :
    Tendsto (fun r : ℝ =>
      liftedFrameNormalization (actualCyclicUpperFrame j x) x r (φ + kapaevSpectralAngle (-j)))
      atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ =>
      liftedFrameNormalization (actualCyclicLowerFrame j x) x r (-φ + kapaevSpectralAngle (-j)))
      atTop (𝓝 1) := by
  let J := kapaevEigenvectorRotation (-j)
  let xj := kapaevRotation (-j) * x
  have hJ : J * J = 1 := kapaevEigenvectorRotation_sq (-j)
  have hxj := actualKapaevRegularSet_inverse_rotation hx j
  obtain ⟨hu, hl⟩ := actual_spectral_identity_limits j hxj hφ
  have hφ' : φ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩
  have hnφ : -φ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hφ.2, Real.pi_pos], by linarith [hφ.1, Real.pi_pos]⟩
  have hConst : Tendsto (fun _ : ℝ => J) atTop (𝓝 J) := tendsto_const_nhds
  constructor
  · have h := (hConst.mul hu).mul hConst
    rw [mul_one, hJ] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [liftedFrameNormalization, actualCyclicUpperFrame,
      rotateActualEntireFrame_lifted_normalization (-j) x (actualEntireMatrix j xj) hr φ,
      liftedSpectralGaugeInv_eq_branchGaugeInv hr hφ', liftedSpectralPhase_eq_infinityTheta _ hr hφ']
    rfl
  · have h := (hConst.mul hl).mul hConst
    rw [mul_one, hJ] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [liftedFrameNormalization, actualCyclicLowerFrame,
      rotateActualEntireFrame_lifted_normalization (-j) x (actualLowerEntireMatrix j xj) hr (-φ),
      liftedSpectralGaugeInv_eq_branchGaugeInv hr hnφ, liftedSpectralPhase_eq_infinityTheta _ hr hnφ]
    rfl

end WP.Analysis.PainleveKapaevActual
