import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneDilation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneWindowReadout
import Papers.WP.Proof.Geometry.MeasuredScaling.ScaleProper

/-! The complete two-sided code, dilated on its own real time line, gives
the exact original distance and natural-volume scaling of the Brownian plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped NNReal ENNReal Topology

namespace WP.V5.Brownian.TangentCoding

private def originalLifetime (w : NonnegativeProperPlanePaths) : NonnegativeLifetimePath :=
  ⟨w.val.val.1,w.property⟩

private def scaledLifetime (Λ : ℝ≥0) (w : NonnegativeProperPlanePaths) : NonnegativeLifetimePath :=
  dilatedLifetime ((Λ : ℝ)^4) ((Λ : ℝ)^2) (sq_nonneg _) (originalLifetime w)

private def scaledLabels (Λ : ℝ≥0) (w : NonnegativeProperPlanePaths) : C(ℝ,ℝ) :=
  ⟨dilatedPath ((Λ : ℝ)^4) Λ w.val.val.2,
    continuous_dilatedPath _ _ _ w.val.val.2.continuous⟩

private theorem scaledProjection_dist (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (w : NonnegativeProperPlanePaths) (s t : ℝ) :
    dist (planeCodeProjection (scaledLifetime Λ w).val (scaledLabels Λ w) (s * (Λ : ℝ)^4))
      (planeCodeProjection (scaledLifetime Λ w).val (scaledLabels Λ w) (t * (Λ : ℝ)^4)) =
      (Λ : ℝ) * dist (planeCodeProjection w.val.val.1 w.val.val.2 s)
        (planeCodeProjection w.val.val.1 w.val.val.2 t) :=
  planeCodeProjection_dist_dilation _ _ _ (pow_pos hΛ 4) hΛ (pow_pos hΛ 2)
    (originalLifetime w) w.val.val.2 s t

private theorem scaledProjection_preimage_ball (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (w : NonnegativeProperPlanePaths) (r : ℝ) :
    let p := planeCodeProjection w.val.val.1 w.val.val.2
    let q := planeCodeProjection (scaledLifetime Λ w).val (scaledLabels Λ w)
    q ⁻¹' closedBall (q 0) r =
      (fun t : ℝ => t * (Λ : ℝ)^4) '' (p ⁻¹' closedBall (p 0) (r / Λ)) := by
  intro p q
  have hT : 0 < (Λ : ℝ)^4 := pow_pos hΛ 4
  have hD (t : ℝ) : dist (q (t * (Λ : ℝ)^4)) (q 0) = (Λ : ℝ) * dist (p t) (p 0) := by
    have he := scaledProjection_dist Λ hΛ w t 0
    rwa [zero_mul] at he
  ext t
  constructor
  · intro ht
    let s := t / (Λ : ℝ)^4
    have hs : s * (Λ : ℝ)^4 = t := div_mul_cancel₀ _ hT.ne'
    refine ⟨s,?_ , hs⟩
    change dist (p s) (p 0) ≤ r / Λ
    apply (le_div_iff₀ hΛ).mpr
    rw [mul_comm, ← hD, hs]
    exact ht
  · rintro ⟨s,hs,rfl⟩
    change dist (q (s * (Λ : ℝ)^4)) (q 0) ≤ r
    rw [hD, mul_comm]
    exact (le_div_iff₀ hΛ).mp hs

private theorem scaledProjection_proper (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (w : NonnegativeProperPlanePaths) (r : ℝ) :
    let q := planeCodeProjection (scaledLifetime Λ w).val (scaledLabels Λ w)
    Bornology.IsBounded (q ⁻¹' closedBall (q 0) r) := by
  intro q
  rw [scaledProjection_preimage_ball Λ hΛ w r]
  obtain ⟨R,hR⟩ := (w.val.property (r / Λ)).subset_closedBall (0 : ℝ)
  apply (isBounded_closedBall (x := (0 : ℝ)) (r := R * (Λ : ℝ)^4)).subset
  rintro _ ⟨t,ht,rfl⟩
  have hb := mem_closedBall.mp (hR ht)
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg Λ.coe_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq,sub_zero] using hb)
    (pow_nonneg Λ.coe_nonneg _)

/-- Dilation on the exact nonnegative proper plane path carrier. The time
change preserves properness by the original root-shift formula. -/
def dilatedProperPlane (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) (w : NonnegativeProperPlanePaths) :
    NonnegativeProperPlanePaths :=
  ⟨⟨((scaledLifetime Λ w).val, scaledLabels Λ w), scaledProjection_proper Λ hΛ w⟩,
    (scaledLifetime Λ w).property⟩

theorem measurable_dilatedProperPlane (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) :
    Measurable (dilatedProperPlane Λ hΛ) := by
  have h : Measurable (fun w : NonnegativeProperPlanePaths => w.val.val) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  have hFirst : Measurable (fun w : NonnegativeProperPlanePaths => (scaledLifetime Λ w).val) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : NonnegativeProperPlanePaths =>
      (Λ:ℝ)^2 * w.val.val.1 (t / (Λ : ℝ)^4))
    exact measurable_const.mul ((continuous_eval_const _).measurable.comp h.fst)
  have hSecond : Measurable (scaledLabels Λ) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : NonnegativeProperPlanePaths =>
      (Λ:ℝ) * w.val.val.2 (t / (Λ : ℝ)^4))
    exact measurable_const.mul ((continuous_eval_const _).measurable.comp h.snd)
  exact (hFirst.prodMk hSecond).subtype_mk.subtype_mk

/-- The real time dilation by Λ⁴ identifies the original scaled Brownian
plane with the code obtained by multiplying lifetimes by Λ² and labels by
Λ. It preserves the root and multiplies the entire natural measure by Λ⁴. -/
theorem dilated_plane_code_rooted_measured_isometry
    (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) (w : NonnegativeProperPlanePaths) :
    RootedMeasuredIsometry
      (scaleProper Λ hΛ (Λ^4) (labelledPlane w.val)).toPointedMeasured
      (labelledPlane (dilatedProperPlane Λ hΛ w).val).toPointedMeasured := by
  let T := (Λ : ℝ)^4
  have hT : 0 < T := pow_pos hΛ 4
  let U := scaleProper Λ hΛ (Λ^4) (labelledPlane w.val)
  let V := labelledPlane (dilatedProperPlane Λ hΛ w).val
  let p : ℝ → U := planeCodeProjection w.val.val.1 w.val.val.2
  let q : ℝ → V := planeCodeProjection (scaledLifetime Λ w).val (scaledLabels Λ w)
  have hp : Function.Surjective p := planeCodeProjection_surjective _ _
  have hq : Function.Surjective q := planeCodeProjection_surjective _ _
  have hDist (s t : ℝ) : dist (q (s*T)) (q (t*T)) = dist (p s) (p t) :=
    scaledProjection_dist Λ hΛ w s t
  let k (x : U) : ℝ := Classical.choose (hp x)
  have hk (x : U) : p (k x) = x := Classical.choose_spec (hp x)
  let f (x : U) := q (k x * T)
  have hfCode (t : ℝ) : f (p t) = q (t*T) := by
    apply eq_of_dist_eq_zero
    change dist (q (k (p t)*T)) (q (t*T)) = 0
    rw [hDist,hk,dist_self]
  have hf : Isometry f := Isometry.of_dist_eq (fun x y => by
    change dist (q (k x*T)) (q (k y*T)) = dist x y
    rw [hDist,hk,hk])
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨t,rfl⟩ := hq y
    refine ⟨p (t / T),?_⟩
    rw [hfCode,div_mul_cancel₀ _ hT.ne']
  let e : U ≃ᵢ V := ⟨Equiv.ofBijective f ⟨hf.injective,hs⟩,hf⟩
  refine ⟨e,?_,?_⟩
  · change f (p 0) = q 0
    rw [hfCode,zero_mul]
  · have hpM : Measurable p := (continuous_planeCodeProjection _ _ w.val.val.2.continuous).measurable
    have hqM : Measurable q := (continuous_planeCodeProjection _ _ (scaledLabels Λ w).continuous).measurable
    have hTime : Measurable (fun t : ℝ => t*T) := measurable_id.mul_const _
    change Measure.map f (((Λ^4:ℝ≥0):ℝ≥0∞) • (volume : Measure ℝ).map p) =
      (volume : Measure ℝ).map q
    rw [Measure.map_smul _ hf.continuous.measurable.aemeasurable,
      Measure.map_map hf.continuous.measurable hpM]
    have heq : f ∘ p = q ∘ (fun t : ℝ => t*T) := funext hfCode
    rw [heq,← Measure.map_map hqM hTime, ← Measure.map_smul _ hqM.aemeasurable]
    have hm : (((Λ^4:ℝ≥0):ℝ≥0∞)) = ENNReal.ofReal |T| := by
      rw [abs_of_pos hT,show T = ((Λ^4:ℝ≥0):ℝ) by simp only [T, NNReal.coe_pow],
        ENNReal.ofReal_coe_nnreal]
    rw [hm,Real.smul_map_volume_mul_right hT.ne']

/-- The natural area of every closed ball of positive radius is strictly
positive and finite on the same actual proper plane code. -/
theorem labelledPlane_closedBall_area_pos (w : ProperPlanePaths) {r : ℝ} (hr : 0 < r) :
    0 < (((labelledPlane w).measure) (closedBall (labelledPlane w).root r)).toReal := by
  let X := labelledPlane w
  let p := planeCodeProjection w.val.1 w.val.2
  have hp := continuous_planeCodeProjection w.val.1 w.val.2 w.val.2.continuous
  have hPos : 0 < X.measure (ball X.root r) := by
    change 0 < (volume : Measure ℝ).map p (ball (p 0) r)
    rw [Measure.map_apply hp.measurable isOpen_ball.measurableSet]
    exact (isOpen_ball.preimage hp).measure_pos _ ⟨0,mem_ball_self hr⟩
  exact ENNReal.toReal_pos (hPos.trans_le (measure_mono ball_subset_closedBall)).ne'
    (isCompact_closedBall X.root r).measure_lt_top.ne

/-- Under this very same time change the actual Lebesgue mass on the
radial sphere at radius r is Λ⁴ times the old mass at r/Λ. -/
theorem labelledPlane_sphere_area_dilation (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (w : NonnegativeProperPlanePaths) (r : ℝ) :
    let X := labelledPlane w.val
    let Y := labelledPlane (dilatedProperPlane Λ hΛ w).val
    Y.measure (sphere Y.root r) = ((Λ^4 : ℝ≥0) : ℝ≥0∞) *
      X.measure (sphere X.root (r / (Λ : ℝ))) := by
  intro X Y
  let T := (Λ : ℝ)^4
  have hT : 0 < T := pow_pos hΛ 4
  let p := planeCodeProjection w.val.val.1 w.val.val.2
  let q := planeCodeProjection (scaledLifetime Λ w).val (scaledLabels Λ w)
  let m (t : ℝ) := t*T
  have hm : Measurable m := measurable_id.mul_const _
  have hp : Measurable p := (continuous_planeCodeProjection _ _ w.val.val.2.continuous).measurable
  have hq : Measurable q :=
    (continuous_planeCodeProjection _ _ (scaledLabels Λ w).continuous).measurable
  let S := q ⁻¹' sphere (q 0) r
  have hS : MeasurableSet S := hq isClosed_sphere.measurableSet
  have hPre : m ⁻¹' S = p ⁻¹' sphere (p 0) (r / (Λ : ℝ)) := by
    ext t
    change dist (q (t*T)) (q 0) = r ↔ dist (p t) (p 0) = r / (Λ : ℝ)
    have hDist := scaledProjection_dist Λ hΛ w t 0
    rw [zero_mul] at hDist
    change dist (q (t*T)) (q 0) = (Λ : ℝ) * dist (p t) (p 0) at hDist
    rw [hDist, mul_comm (Λ : ℝ), eq_div_iff hΛ.ne']
  have he := congrArg (fun μ : Measure ℝ => μ S) (Real.smul_map_volume_mul_right hT.ne')
  change (ENNReal.ofReal |T| • Measure.map m volume) S = volume S at he
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hS, hPre] at he
  have hMass : ENNReal.ofReal |T| = ((Λ^4 : ℝ≥0) : ℝ≥0∞) := by
    rw [abs_of_pos hT, show T = ((Λ^4:ℝ≥0) : ℝ) by simp only [T, NNReal.coe_pow],
      ENNReal.ofReal_coe_nnreal]
  rw [hMass] at he
  change (volume : Measure ℝ).map q (sphere (q 0) r) = _ * (volume : Measure ℝ).map p
    (sphere (p 0) (r / (Λ : ℝ)))
  rw [Measure.map_apply hq isClosed_sphere.measurableSet,
    Measure.map_apply hp isClosed_sphere.measurableSet]
  exact he.symm

end WP.V5.Brownian.TangentCoding
