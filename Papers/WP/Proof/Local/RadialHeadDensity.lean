import Papers.WP.Proof.Local.RadialBridgeMoment
import Papers.WP.Proof.Local.RadialOccupationControl
import Papers.WP.Proof.Local.RadialSphereMeasure

/-! Absolute continuity of the head occupation measure of the original normalized snake. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC
open scoped ProbabilityTheory

theorem snake_label_density_bound (a : ℝ) (t : I) (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    normalizedFiniteSnakeLaw.toMeasure {w | w.2 (t : ℝ) ∈ closedBall (0 : ℝ) a} ≤
      headMajorant t * ENNReal.ofReal (2 * a) := by
  let S := closedBall (0 : ℝ) a
  let μ := normalizedExcursionRadialBridgeLaw.toMeasure
  let K := finiteSnakeLabelKernelOnPaths (zero_le_one : (0 : ℝ) ≤ 1)
  have hpos : ∀ᵐ e ∂μ, 0 < e (t : ℝ) := by
    rw [ae_iff]
    simp only [not_lt]
    exact le_antisymm (by simpa using normalizedExcursion_small_radius_le t ht 0) bot_le
  have hB : MeasurableSet {w : RealCode | w.2 (t : ℝ) ∈ S} :=
    ((ContinuousMap.measurable_eval _).comp measurable_snd) measurableSet_closedBall
  change (μ ⊗ₘ K) {w : RealCode | w.2 (t : ℝ) ∈ S} ≤ _
  rw [Measure.compProd_apply hB]
  calc
    _ ≤ ∫⁻ e : C(ℝ, ℝ), invRoot (e (t : ℝ)) * ENNReal.ofReal (2 * a) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hpos, ae_holder_normalizedExcursionRadialBridgeLaw] with e he hh
      obtain ⟨hG, hMean, hCov⟩ :=
        finiteSnakeLabelKernelOnPaths_moments zero_le_one e hh.1 hh.2
      have hL := hG.hasGaussianLaw_eval t
      have hVar : finiteLifetimeCovariance e t t = e t := by
        change sInf (e '' uIcc (t : ℝ) t) = e t
        rw [uIcc_self, image_singleton, csInf_singleton]
      have hD : (K e).map (fun z => z (t : ℝ)) = gaussianReal 0 (e t).toNNReal := by
        rw [hL.map_eq_gaussianReal, hMean t t.property, ← covariance_self hL.aemeasurable,
          hCov t t.property t t.property, hVar]
      have h := gaussianReal_local (e t).toNNReal (Real.toNNReal_pos.mpr he) S
        measurableSet_closedBall
      rw [← hD, Measure.map_apply (ContinuousMap.measurable_eval _) measurableSet_closedBall,
        Real.coe_toNNReal _ he.le, Real.volume_closedBall] at h
      exact h
    _ ≤ _ := by
      rw [lintegral_mul_const _ (f := fun e : C(ℝ, ℝ) => invRoot (e (t : ℝ)))
        (measurable_invRoot.comp (ContinuousMap.measurable_eval _))]
      exact mul_le_mul_left (excursion_invRoot_bound t ht) _

/-- A uniform label has linear small-ball probabilities at the origin. -/
theorem uniformHead_bound (a : ℝ) :
    ((normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map uniformHead)
        (closedBall 0 a) ≤
      (∫⁻ t : I, headMajorant t) * ENNReal.ofReal (2*a) := by
  have hm : Measurable headMajorant := by
    unfold headMajorant
    exact measurable_const.add (((measurable_invRoot.comp measurable_subtype_coe).add
      (measurable_invRoot.comp (measurable_const.sub measurable_subtype_coe))).mul
      measurable_const)
  rw [Measure.map_apply measurable_uniformHead measurableSet_closedBall,
    Measure.prod_apply_symm (measurable_uniformHead measurableSet_closedBall),
    ← lintegral_mul_const _ hm]
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ne (volume : Measure I) 0, Measure.ae_ne (volume : Measure I) 1]
    with t h₀ h₁
  exact snake_label_density_bound a t
    ⟨lt_of_le_of_ne t.property.1 (fun h => h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne t.property.2 (fun h => h₁ (Subtype.ext h))⟩

/-- No external occupation-density input is used. -/
theorem normalized_head_occupation_ac :
    ∀ᵐ w ∂normalizedFiniteSnakeLaw.toMeasure,
      (volume : Measure I).map (fun t : I => w.2 t) ≪ (volume : Measure ℝ) :=
  occupation_ac_of_head_bound headMajorant_finite (fun a _ => uniformHead_bound a)

/-- Absolute continuity of the radial distribution in the actual marked sphere. -/
theorem marked_sphere_radial_ac (hMin : PublishedBrownianMinimumDistanceLaw) :
    ∀ᵐ p ∂(normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)),
      (volume : Measure I).map (fun t => (chainEDistance (finiteTreeSame 1 p.1.1)
        (finiteCost 1 p.1.2) p.2 t).toReal) ≪ (volume : Measure ℝ) :=
  ae_sphere_radial_ac hMin normalized_head_occupation_ac

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
