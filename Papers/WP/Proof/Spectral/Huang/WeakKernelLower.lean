import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeContinuousMultiplier
import Mathlib.MeasureTheory.Integral.Prod

/-! Recovery of a diagonal bound by continuous tests on arbitrarily small balls. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace WP.V5.AmbientSpectral

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

private theorem test_integrable (K : X → X → ℝ) (hK : Continuous (Function.uncurry K))
    (a : X → ℝ) (ha : Continuous a) (hs : HasCompactSupport a) :
    Integrable (fun z : X × X => a z.1 * (K z.1 z.2 * a z.2)) (μ.prod μ) := by
  have hcont := (ha.comp continuous_fst).mul (hK.mul (ha.comp continuous_snd))
  apply hcont.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (hs.prod hs) ?_
  intro z hz
  by_cases h : z.1 ∈ tsupport a
  · have hh : z.2 ∉ tsupport a := fun t => hz ⟨h, t⟩
    simp [image_eq_zero_of_notMem_tsupport hh]
  · simp [image_eq_zero_of_notMem_tsupport h]

private theorem test_re (K : X → X → ℝ) (hK : Continuous (Function.uncurry K))
    (a : X → ℝ) (ha : Continuous a) (hs : HasCompactSupport a) :
    (∫ x, inner ℂ (a x : ℂ)
        (∫ y, (K x y : ℂ) * (a y : ℂ) ∂μ) ∂μ).re =
      ∫ z : X × X, a z.1 * (K z.1 z.2 * a z.2) ∂μ.prod μ := by
  rw [integral_prod _ (test_integrable μ K hK a ha hs)]
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, RCLike.inner_apply,
    Complex.conj_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_re, integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun _ => mul_comm _ _))

private theorem test_diag [Measure.IsOpenPosMeasure μ]
    (K : X → X → ℝ) (hK : Continuous (Function.uncurry K))
    (h : ∀ (a : X → ℝ), Continuous a → HasCompactSupport a →
      ∀ M : ℝ, (∀ q, ‖(a q : ℂ)‖ ≤ M) → MemLp (fun q => (a q : ℂ)) 2 μ →
      0 ≤ ∫ z : X × X, a z.1 * (K z.1 z.2 * a z.2) ∂μ.prod μ)
    (q : X) : 0 ≤ K q q := by
  by_contra! hneg
  have hn := (isOpen_lt hK continuous_const).mem_nhds
    (show (q, q) ∈ {z | Function.uncurry K z < (0 : ℝ)} from hneg)
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhds_iff.mp hn
  let a (x : X) := max (r - dist x q) 0
  have ha : Continuous a := by unfold a; fun_prop
  have hnn (x : X) : 0 ≤ a x := le_max_right _ _
  have hz (x : X) (hx : r ≤ dist x q) : a x = 0 :=
    max_eq_right (sub_nonpos.mpr hx)
  have hs : HasCompactSupport a := by
    refine HasCompactSupport.intro (isCompact_closedBall q r) ?_
    exact fun x hx => hz x (le_of_not_ge (mt mem_closedBall.mpr hx))
  have hm (x : X) : ‖(a x : ℂ)‖ ≤ r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact max_le (sub_le_self _ dist_nonneg) hr.le
  have hu : MemLp (fun x => (a x : ℂ)) 2 μ :=
    MemLp.of_bound (Complex.continuous_ofReal.comp ha).aestronglyMeasurable r
      (Filter.Eventually.of_forall hm)
  let f (z : X × X) := a z.1 * (K z.1 z.2 * a z.2)
  have hfp : 0 ≤ fun z => -(f z) := by
    intro z
    change 0 ≤ -(a z.1 * (K z.1 z.2 * a z.2))
    by_cases h₁ : dist z.1 q < r
    · by_cases h₂ : dist z.2 q < r
      · have hk : K z.1 z.2 < 0 := ht (mem_ball.mpr (by
          rw [Prod.dist_eq]
          exact max_lt h₁ h₂))
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hnn _)
          (mul_nonpos_of_nonpos_of_nonneg hk.le (hnn _)))
      · simp [hz _ (le_of_not_gt h₂)]
    · simp [hz _ (le_of_not_gt h₁)]
  have hfc : Continuous f := (ha.comp continuous_fst).mul (hK.mul (ha.comp continuous_snd))
  have hq : a q = r := by simp [a, hr.le]
  have hpos := integral_pos_of_integrable_nonneg_nonzero (x := (q, q))
    hfc.neg (test_integrable μ K hK a ha hs).neg hfp
    (by simp [f, hq, hr.ne', hneg.ne])
  change 0 < ∫ z : X × X, -(f z) ∂μ.prod μ at hpos
  rw [integral_neg] at hpos
  exact (not_lt_of_ge (h a ha hs r hm hu)) (neg_pos.mp hpos)

variable [Measure.IsOpenPosMeasure μ]

theorem weak_kernel_lower
    (K : X → X → ℝ) (hK : Continuous (Function.uncurry K)) (c : ℝ)
    (h : ∀ (v : X → ℂ), Continuous v → ∀ M : ℝ, (∀ q, ‖v q‖ ≤ M) → MemLp v 2 μ →
      c * ‖∫ x, v x ∂μ‖ ^ 2 ≤
        (∫ x, inner ℂ (v x) (∫ y, (K x y : ℂ) * v y ∂μ) ∂μ).re)
    (q : X) : c ≤ K q q := by
  apply sub_nonneg.mp
  refine test_diag μ (fun x y => K x y - c) (hK.sub continuous_const) ?_ q
  intro a ha hs M hm hu
  have hh := h (fun x => (a x : ℂ)) (Complex.continuous_ofReal.comp ha) M hm hu
  rw [test_re μ K hK a ha hs, integral_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at hh
  have hc : (∫ z : X × X, a z.1 * (c * a z.2) ∂μ.prod μ) = c * (∫ x, a x ∂μ) ^ 2 := by
    rw [integral_prod _ (test_integrable μ (fun _ _ => c) continuous_const a ha hs)]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
    ring
  rw [← hc] at hh
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub (test_integrable μ K hK a ha hs)
    (test_integrable μ (fun _ _ => c) continuous_const a ha hs)]
  exact sub_nonneg.mpr hh

theorem weak_kernel_signed
    (K J : X → X → ℝ) (hK : Continuous (Function.uncurry K))
    (hJ : Continuous (Function.uncurry J)) (c t : ℝ)
    (h : ∀ (v : X → ℂ), Continuous v → ∀ M : ℝ, (∀ q, ‖v q‖ ≤ M) → MemLp v 2 μ →
      0 ≤ c * (∫ x, inner ℂ (v x) (∫ y, (K x y : ℂ) * v y ∂μ) ∂μ).re +
        t * (∫ x, inner ℂ (v x) (∫ y, (J x y : ℂ) * v y ∂μ) ∂μ).re)
    (q : X) : 0 ≤ c * K q q + t * J q q := by
  refine test_diag μ (fun x y => c * K x y + t * J x y)
    ((continuous_const.mul hK).add (continuous_const.mul hJ)) ?_ q
  intro a ha hs M hm hu
  have hh := h (fun x => (a x : ℂ)) (Complex.continuous_ofReal.comp ha) M hm hu
  rw [test_re μ K hK a ha hs, test_re μ J hJ a ha hs] at hh
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((test_integrable μ K hK a ha hs).const_mul c)
    ((test_integrable μ J hJ a ha hs).const_mul t)] at hh
  convert hh using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by ring)

end WP.V5.AmbientSpectral
