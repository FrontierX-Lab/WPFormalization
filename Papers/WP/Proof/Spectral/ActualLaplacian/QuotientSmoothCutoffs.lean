import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.UpperAveraging
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRelaxedCoarea
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientGradientPeriodization

noncomputable section

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ContDiff ENNReal NNReal ComplexConjugate Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def centre : ActualPDE.Surface Γ := OrbitSurface.projection Γ UpperHalfPlane.I

private def radius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem radius_pos (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity

private def rawCutoff (n : ℕ) (x : ActualPDE.Surface Γ) : ℝ :=
  clippedRamp (-(2 * radius n)) (radius n) (-dist x (centre Γ))

private theorem rawCutoff_bounds (n : ℕ) (x : ActualPDE.Surface Γ) :
    0 ≤ rawCutoff Γ n x ∧ rawCutoff Γ n x ≤ 1 := by
  constructor
  · exact le_min (le_max_right _ _) zero_le_one
  · exact min_le_right _ _

private theorem rawCutoff_zero (n : ℕ) {x : ActualPDE.Surface Γ}
    (hx : 2 * radius n ≤ dist x (centre Γ)) : rawCutoff Γ n x = 0 :=
  clippedRamp_eq_zero (radius_pos n) (by linarith)

private theorem rawCutoff_one (n : ℕ) {x : ActualPDE.Surface Γ}
    (hx : dist x (centre Γ) ≤ radius n) : rawCutoff Γ n x = 1 :=
  clippedRamp_eq_one (radius_pos n) (by linarith)

private theorem rawCutoff_lipschitz (n : ℕ) :
    LipschitzWith (Real.toNNReal (radius n)⁻¹) (rawCutoff Γ n) := by
  have hdist : LipschitzWith 1 (fun x : ActualPDE.Surface Γ => -dist x (centre Γ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, neg_sub_neg, NNReal.coe_one, one_mul]
    rw [abs_le]
    have h₁ := dist_triangle x y (centre Γ)
    have h₂ := dist_triangle y x (centre Γ)
    rw [dist_comm y x] at h₂
    exact ⟨by linarith, by linarith⟩
  change LipschitzWith _ (clippedRamp (-(2 * radius n)) (radius n) ∘ _)
  simpa only [mul_one] using (lipschitzWith_clippedRamp _ (radius_pos n)).comp hdist

private theorem projection_lipschitz : LipschitzWith 1 (OrbitSurface.projection Γ) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simpa only [NNReal.coe_one, one_mul] using OrbitSurface.dist_projection_le Γ a b

private theorem average_invariant (f : ActualPDE.Surface Γ → ℝ) (γ : Γ) (z : ℍ) :
    average (f ∘ OrbitSurface.projection Γ) (γ • z) =
      average (f ∘ OrbitSurface.projection Γ) z := by
  let g := (γ : SL(2, ℝ))
  change (∫ w : ℍ, kernel (g • z) w * f (OrbitSurface.projection Γ w)) =
    ∫ w : ℍ, kernel z w * f (OrbitSurface.projection Γ w)
  let k (w : ℍ) := kernel (g • z) w * f (OrbitSurface.projection Γ w)
  have hPres : MeasurePreserving (fun w : ℍ => g • w) volume volume :=
    OrbitSurface.measurePreserving_action Γ γ
  change (∫ w : ℍ, k w) = _
  rw [← hPres.integral_comp (Homeomorph.smul g).measurableEmbedding k]
  apply integral_congr_ae
  exact ae_of_all _ (fun w => by
    change kernel (g • z) (g • w) * f (OrbitSurface.projection Γ (γ • w)) = _
    rw [kernel_invariant, OrbitSurface.projection_smul])

private def smoothCutoff (n : ℕ) : ActualPDE.Surface Γ → ℝ :=
  Quotient.lift (average (rawCutoff Γ n ∘ OrbitSurface.projection Γ)) (by
    intro z w he
    obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (Quotient.sound he)
    rw [← hγ, average_invariant Γ (rawCutoff Γ n) γ z])

private theorem smoothCutoff_projection (n : ℕ) (z : ℍ) :
    smoothCutoff Γ n (OrbitSurface.projection Γ z) =
      average (rawCutoff Γ n ∘ OrbitSurface.projection Γ) z := rfl

private theorem smoothCutoff_bounds (n : ℕ) (x : ActualPDE.Surface Γ) :
    0 ≤ smoothCutoff Γ n x ∧ smoothCutoff Γ n x ≤ 1 := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
  rw [smoothCutoff_projection]
  unfold CutoffSmoothing.average
  have hq := (rawCutoff_lipschitz Γ n).continuous.comp (OrbitSurface.continuous_projection Γ)
  have hm := average_integrand_integrable hq z
  exact ⟨integral_nonneg (fun w => mul_nonneg (kernel_nonneg z w)
      (rawCutoff_bounds Γ n _).1), (integral_mono hm (kernel_integrable z)
        (fun w => by
          change kernel z w * rawCutoff Γ n (OrbitSurface.projection Γ w) ≤ kernel z w
          exact (mul_le_mul_of_nonneg_left (rawCutoff_bounds Γ n _).2
            (kernel_nonneg z w)).trans_eq (mul_one _))).trans_eq (kernel_integral_eq_one z)⟩

private theorem smoothCutoff_compact (n : ℕ) : HasCompactSupport (smoothCutoff Γ n) := by
  apply (isCompact_closedBall (centre Γ) (2 * radius n + 3)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hNot
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
  have hDist : 2 * radius n + 3 < dist (OrbitSurface.projection Γ z) (centre Γ) :=
    lt_of_not_ge hNot
  apply hx
  rw [smoothCutoff_projection]
  change (∫ w : ℍ, kernel z w * rawCutoff Γ n (OrbitSurface.projection Γ w)) = 0
  have hGone (w : ℍ) : kernel z w * rawCutoff Γ n (OrbitSurface.projection Γ w) = 0 := by
    by_cases hw : w ∈ tsupport (kernel z)
    · have hClose := kernel_support z hw
      have hPr := OrbitSurface.dist_projection_le Γ z w
      have hT := dist_triangle (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ w) (centre Γ)
      rw [Metric.mem_closedBall, dist_comm] at hClose
      have h := rawCutoff_zero Γ n (by linarith)
      simp [h]
    · simp only [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  simp only [hGone, integral_zero]

private theorem smoothCutoff_eventually_eq_one (x : ActualPDE.Surface Γ) :
    ∀ᶠ n in atTop, smoothCutoff Γ n x = 1 := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
  obtain ⟨N, hN⟩ := exists_nat_gt (dist (OrbitSurface.projection Γ z) (centre Γ) + 3)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [smoothCutoff_projection]
  change (∫ w : ℍ, kernel z w * rawCutoff Γ n (OrbitSurface.projection Γ w)) = 1
  rw [← kernel_integral_eq_one z]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  by_cases hw : w ∈ tsupport (kernel z)
  · have hClose := kernel_support z hw
    have hPr := OrbitSurface.dist_projection_le Γ w z
    have hT := dist_triangle (OrbitSurface.projection Γ w) (OrbitSurface.projection Γ z) (centre Γ)
    rw [Metric.mem_closedBall] at hClose
    have h := rawCutoff_one Γ n (by dsimp only [radius]; linarith)
    simp [h]
  · simp only [image_eq_zero_of_notMem_tsupport hw, zero_mul]

/-- The complete original quotient has smooth proper cutoffs with a uniform
physical gradient bound and pointwise eventual equality to one. -/
theorem exists_actual_smooth_cutoffs :
    ∃ C : ℝ, 0 < C ∧ ∃ χ : ℕ → ActualPDE.Surface Γ → ℝ,
      ∀ n, HasCompactSupport (χ n) ∧
        (∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ fun x => (χ n x : ℂ))
          ActualPDE.upperHalfPlaneSet ∧
        (∀ z : ℍ,
          (hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ fun x => (χ n x : ℂ))
            (ActualPDE.zeroExtendedLift Γ fun x => (χ n x : ℂ)) z).re ≤
              2 * (C / ((n : ℝ) + 1)) ^ 2) ∧
        ∀ x, ∀ᶠ m in atTop, χ m x = 1 := by
  obtain ⟨C, hC, hDeriv⟩ := exists_average_physical_derivative_bound
  refine ⟨C, hC, smoothCutoff Γ, fun n => ?_⟩
  let q := rawCutoff Γ n ∘ OrbitSurface.projection Γ
  have hq : LipschitzWith (Real.toNNReal (radius n)⁻¹) q := by
    simpa only [mul_one] using (rawCutoff_lipschitz Γ n).comp (projection_lipschitz Γ)
  let L := ActualPDE.zeroExtendedLift Γ fun x => (smoothCutoff Γ n x : ℂ)
  have hLift : L = fun z => (complexAverage q z : ℂ) := by
    funext z
    by_cases hz : 0 < z.im
    · simp only [L, ActualPDE.zeroExtendedLift, dite_eq_left hz, complexAverage, q]
      exact congrArg Complex.ofReal (smoothCutoff_projection Γ n ⟨z, hz⟩)
    · simp only [L, ActualPDE.zeroExtendedLift, dite_eq_right hz, complexAverage, Complex.ofReal_zero]
  have hl : ContDiffOn ℝ ∞ L ActualPDE.upperHalfPlaneSet := by
    rw [hLift]
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (complexAverage_smooth hq.continuous)
  refine ⟨smoothCutoff_compact Γ n, smoothCutoff_bounds Γ n, hl, ?_,
    smoothCutoff_eventually_eq_one Γ⟩
  intro z
  let A := fderiv ℝ (complexAverage q) (z : ℂ)
  have hS := (complexAverage_smooth hq.continuous _ z.im_pos).contDiffAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hDF : fderiv ℝ L (z : ℂ) = Complex.ofRealCLM.comp A := by
    rw [hLift]
    exact (Complex.ofRealCLM.hasFDerivAt.comp _
      (hS.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hNorm : z.im * ‖A‖ ≤ C / ((n : ℝ) + 1) := by
    have h := hDeriv _ q hq z
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (radius_pos n).le)] at h
    change z.im * ‖A‖ ≤ C * (radius n)⁻¹ at h
    exact h.trans_eq (div_eq_mul_inv _ _).symm
  have hApply (v : ℂ) (hv : ‖v‖ = 1) :
      z.im * ‖fderiv ℝ L (z : ℂ) v‖ ≤ C / ((n : ℝ) + 1) := by
    rw [hDF, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left (by simpa only [hv, mul_one] using A.le_opNorm v)
      z.im_pos.le).trans hNorm
  have hzD (v : ℂ) (hv : ‖v‖ = 1) :
      (z.im * ‖fderiv ℝ L (z : ℂ) v‖) ^ 2 ≤ (C / ((n : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hApply v hv) 2
  have hRe (v : ℂ) :
      (conj (fderiv ℝ L (z : ℂ) v) * fderiv ℝ L (z : ℂ) v).re =
        ‖fderiv ℝ L (z : ℂ) v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  change (hyperbolicGradientPair L L z).re ≤ _
  simp only [hyperbolicGradientPair, gradientPair, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, hRe]
  nlinarith [hzD 1 norm_one, hzD Complex.I Complex.norm_I]

end WP.V5.Task2.CriticalMoving.ActualOperator
