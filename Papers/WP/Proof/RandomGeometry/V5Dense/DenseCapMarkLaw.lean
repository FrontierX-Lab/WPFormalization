import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkTransform
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The area-biased growing cap marks converge to the ordinary Gamma law.
Integer Laplace probes are polynomial moments after (v\mapsto e^{-v}). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory ProbabilityTheory
open WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped Topology ENNReal Polynomial

/-- The Gamma law in (18.5), with shape (1/2) and rate (1). -/
def capMarkGammaLaw : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure (1 / 2) 1, isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one⟩

/-- Compact range for the transform of a nonnegative mark. The extension
to negative real arguments uses the endpoint (1). -/
def expNegMark (v : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-max v 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

theorem expNegMark_continuous : Continuous expNegMark :=
  (Real.continuous_exp.comp ((continuous_id.max continuous_const).neg)).subtype_mk _

theorem capMarkPMF_hasSum (P : PsiTheory) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) xCritical) :
    HasSum (fun j : ℕ => ENNReal.ofReal (denseCapMarkWeight P x j)) 1 := by
  apply ENNReal.summable.hasSum_iff.mpr
  rw [← ENNReal.ofReal_tsum_of_nonneg (denseCapMarkWeight_nonneg P hx)
    (denseCapMarkWeight_hasSum_one P hx).summable, (denseCapMarkWeight_hasSum_one P hx).tsum_eq]
  exact ENNReal.ofReal_one

/-- The normalized area-biased probability law of the original marks.
At indices before the physical saddle range, use the limiting law. -/
def capMarkLaw (P : PsiTheory) (g n : ℕ) : ProbabilityMeasure ℝ :=
  if h : primitiveSaddleX g n ∈ Ico (0 : ℝ) xCritical then
    let p : PMF ℕ := ⟨_, capMarkPMF_hasSum P h⟩
    let q : ProbabilityMeasure ℕ := ⟨p.toMeasure, inferInstance⟩
    q.map (fun j => denseEpsilon g n * ((j : ℝ)+1))
  else capMarkGammaLaw

private theorem gammaPDF_eq_zero_of_nonpos_half (v : ℝ) (hv : v ≤ 0) :
    gammaPDF (1/2) 1 v = 0 := by
  rcases hv.lt_or_eq with hl | he
  · exact gammaPDF_of_neg hl
  · subst v
    rw [gammaPDF_of_nonneg le_rfl, Real.zero_rpow (by norm_num : (1/2 : ℝ)-1 ≠ 0)]
    simp

theorem capMarkGammaLaw_ae_pos : ∀ᵐ v ∂(capMarkGammaLaw : Measure ℝ), 0 < v := by
  have hzero : (capMarkGammaLaw : Measure ℝ) (Iic 0) = 0 := by
    change (volume.withDensity (gammaPDF (1/2) 1)) (Iic 0) = 0
    rw [withDensity_apply _ measurableSet_Iic, setLIntegral_congr_fun measurableSet_Iic]
    · exact lintegral_zero
    · exact gammaPDF_eq_zero_of_nonpos_half
  rw [ae_iff]
  have hset : {v : ℝ | ¬0 < v} = Iic 0 := by ext v; exact not_lt
  rwa [hset]

private theorem capMarkGammaLaw_integral_power (r : ℕ) :
    (∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ)^r
      ∂(capMarkGammaLaw.map expNegMark : Measure _)) = (Real.sqrt (1+(r : ℝ)))⁻¹ := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map expNegMark_continuous.measurable.aemeasurable (by fun_prop)]
  change (∫ v, (Real.exp (-max v 0))^r ∂(volume.withDensity (gammaPDF (1/2) 1))) = _
  have hpdf : Measurable (gammaPDF (1/2) 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  rw [integral_withDensity_eq_integral_toReal_smul hpdf
    (ae_of_all volume (fun v => by unfold gammaPDF; exact ENNReal.ofReal_lt_top))]
  have hz (v : ℝ) (hv : v ∉ Ioi (0 : ℝ)) :
      (gammaPDF (1/2) 1 v).toReal • Real.exp (-max v 0)^r = 0 := by
    rw [gammaPDF_eq_zero_of_nonpos_half v (not_lt.mp hv)]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hfun (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      (gammaPDF (1/2) 1 v).toReal • Real.exp (-max v 0)^r =
        (1/Real.Gamma (1/2)) * (v^((1/2 : ℝ)-1) * Real.exp (-((1 + (r : ℝ)) * v))) := by
    have hV : 0 < v := hv
    rw [max_eq_left hV.le, ← Real.exp_nat_mul, smul_eq_mul, gammaPDF_of_nonneg hV.le,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [Real.one_rpow, one_mul]
    rw [mul_assoc, ← Real.exp_add]
    rw [show -v + (r : ℝ) * -v = -((1 + (r : ℝ)) * v) by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1/2) (by positivity)]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div]
  field_simp [show Real.Gamma (1/2 : ℝ) ≠ 0 from (Real.Gamma_pos_of_pos (by norm_num)).ne']

private theorem capMarkLaw_integral_power (P : PsiTheory) {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (r : ℕ) :
    (∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ)^r
      ∂((capMarkLaw P g n).map expNegMark : Measure _)) =
      ∑' j : ℕ, denseCapMarkWeight P (primitiveSaddleX g n) j *
        Real.exp (-(r : ℝ) * (denseEpsilon g n * ((j : ℝ)+1))) := by
  let x := primitiveSaddleX g n
  have h := dense_parameters_positive P g n hg hn
  have hx : x ∈ Ico (0 : ℝ) xCritical := ⟨h.1.1.le,h.1.2⟩
  let p : PMF ℕ := ⟨_, capMarkPMF_hasSum P hx⟩
  unfold capMarkLaw
  rw [dite_eq_left hx, ProbabilityMeasure.toMeasure_map,
    integral_map expNegMark_continuous.measurable.aemeasurable (by fun_prop)]
  change (∫ v : ℝ, ((expNegMark v : ℝ)^r) ∂(p.toMeasure.map
    (fun j : ℕ => denseEpsilon g n * ((j : ℝ)+1)))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  change (∫ j, (((expNegMark (denseEpsilon g n * ((j : ℝ)+1))) : ℝ)^r)
    ∂p.toMeasure) = _
  have hi : Integrable (fun j : ℕ => (((expNegMark (denseEpsilon g n * ((j : ℝ)+1))) : ℝ)^r))
      p.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    exact ae_of_all _ fun j => by
      have hj := (expNegMark (denseEpsilon g n * ((j : ℝ)+1))).property
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hj.1 r)]
      exact pow_le_one₀ hj.1 hj.2
  rw [PMF.integral_eq_tsum p _ hi]
  apply tsum_congr
  intro j
  change (ENNReal.ofReal (denseCapMarkWeight P x j)).toReal •
    (Real.exp (-max (denseEpsilon g n * ((j : ℝ)+1)) 0))^r = _
  rw [ENNReal.toReal_ofReal (denseCapMarkWeight_nonneg P hx j), smul_eq_mul,
    max_eq_left (mul_nonneg h.2.1.le (by positivity)), ← Real.exp_nat_mul]
  congr 2
  ring

private theorem compact_mark_convergence_of_powers
    (μ : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (hm : ∀ r : ℕ, Tendsto (fun g => ∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ)^r ∂(μ g : Measure _))
      atTop (𝓝 (∫ y : Set.Icc (0 : ℝ) 1, (y : ℝ)^r ∂(ν : Measure _)))) :
    Tendsto μ atTop (𝓝 ν) := by
  let K := Set.Icc (0 : ℝ) 1
  let : CompactSpace K := by dsimp only [K]; infer_instance
  have integ (a : ProbabilityMeasure K) {h : K → ℝ} (hh : Continuous h) :
      Integrable h (a : Measure K) := hh.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace h)
  have Ipoly (a : ProbabilityMeasure K) (p : ℝ[X]) :
      (∫ y : K, p.eval (y : ℝ) ∂(a : Measure K)) =
        ∑ r ∈ Finset.range (p.natDegree + 1), p.coeff r *
          (∫ y : K, (y : ℝ)^r ∂(a : Measure K)) := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ (fun i _ => integ a (by fun_prop))]
    apply Finset.sum_congr rfl
    intro r _
    exact integral_const_mul _ _
  have hpoly (p : ℝ[X]) :
      Tendsto (fun g => ∫ y : K, p.eval (y : ℝ) ∂(μ g : Measure K)) atTop
        (𝓝 (∫ y : K, p.eval (y : ℝ) ∂(ν : Measure K))) := by
    simp_rw [Ipoly]
    exact tendsto_finsetSum _ fun r _ => (hm r).const_mul (p.coeff r)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c : C(K, ℝ) := ⟨f, f.continuous⟩
  obtain ⟨q, hq⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (polynomialFunctions K) (polynomialFunctions_separatesPoints K) c (ε/3) (by positivity)
  obtain ⟨p,hp⟩ := (show (q : C(K, ℝ)) ∈ Set.range (Polynomial.toContinuousMapOnAlgHom K)
    from polynomialFunctions_coe K ▸ q.property)
  have hnear (a : ProbabilityMeasure K) :
      |(∫ y : K, p.eval (y : ℝ) ∂(a : Measure K)) -
        (∫ y : K, f y ∂(a : Measure K))| ≤ ε/3 := by
    rw [← integral_sub (integ a (by fun_prop)) (integ a f.continuous)]
    have hb := norm_integral_le_of_norm_le_const (μ:=(a : Measure K))
      (f:=fun y => p.eval (y : ℝ) - f y) (C:=ε/3) (ae_of_all _ (fun y => ?_))
    · simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hb
    · change ‖((Polynomial.toContinuousMapOnAlgHom K) p - c) y‖ ≤ ε/3
      rw [hp]
      exact (ContinuousMap.norm_coe_le_norm _ _).trans hq.le
  filter_upwards [Metric.tendsto_nhds.mp (hpoly p) (ε/3) (by positivity)] with g hg
  rw [Real.dist_eq] at hg ⊢
  have h1 := abs_le.mp (hnear (μ g))
  have h2 := abs_le.mp (hnear ν)
  have h3 := abs_lt.mp hg
  exact abs_lt.mpr ⟨by linarith [h1.1,h2.2,h3.1],by linarith [h1.2,h2.1,h3.2]⟩

/-- The original area-biased mark law converges to the Gamma factor of
(18.5), on the compactified mark coordinate (v\mapsto e^{-v}). -/
theorem denseCapMark_compact_law_tendsto (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => (capMarkLaw P g (n g)).map expNegMark) atTop
      (𝓝 (capMarkGammaLaw.map expNegMark)) := by
  apply compact_mark_convergence_of_powers
  intro r
  rw [capMarkGammaLaw_integral_power]
  apply (denseCapMark_transform_tendsto P n hn (r : ℝ) ((by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg r))).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hng
  exact (capMarkLaw_integral_power P hg hng r).symm

end WP.V5.DenseCapCount
