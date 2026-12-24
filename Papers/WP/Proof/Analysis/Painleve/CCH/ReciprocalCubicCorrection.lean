import Papers.WP.Proof.Analysis.Painleve.CCH.ReciprocalQuadraticLog

/-! Actual cubic minus quadratic negative-root reciprocals, with a genuine compact DCT. -/
noncomputable section
namespace WP.Analysis.PainleveReciprocalRenormalization
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open scoped Topology

def scalarRoot (s : ℂ) (u : ℝ) : ℂ := -sqrt (nativeCubic (u : ℂ) s)
def scalarReciprocal (s : ℂ) (u : ℝ) : ℂ := 1 / scalarRoot s u
def cubicPrincipalRoot (t u : ℝ) : ℂ := sqrt (nativeCubic (u : ℂ) ((t : ℂ) * I))
def cubicCorrection (t u : ℝ) : ℂ := scalarReciprocal ((t : ℂ) * I) u - quadraticReciprocal t u

lemma scalarRoot_eq_lineRoot (s : ℂ) (u : ℝ) :
    scalarRoot s u = lowerLineRoot s (((u + 4) / 5 : ℝ) : ℂ) := by
  have he : lowerLineCoordinate (((u + 4) / 5 : ℝ) : ℂ) = (u : ℂ) := by
    unfold lowerLineCoordinate
    push_cast
    ring
  rw [scalarRoot, lowerLineRoot, he]

lemma scalarRoot_square (s : ℂ) (u : ℝ) : scalarRoot s u ^ 2 = nativeCubic (u : ℂ) s := by
  rw [scalarRoot, neg_sq, lowerSqrt_square]

lemma cubicEnergy_im (t u : ℝ) : (nativeCubic (u : ℂ) ((t : ℂ) * I)).im = t := by
  simp [nativeCubic, pow_succ, Complex.mul_im]

lemma cubicPrincipalRoot_ne_zero {t : ℝ} (ht : 0 < t) (u : ℝ) :
    cubicPrincipalRoot t u ≠ 0 := by
  have hi : 0 < (cubicPrincipalRoot t u).im :=
    lowerSqrt_im_pos_of_im_pos (by rw [cubicEnergy_im]; exact ht)
  intro he
  rw [he, zero_im] at hi
  linarith

lemma principal_sqrt_re_lower {z : ℂ} {a : ℝ} (hz : a ^ 2 ≤ z.re) :
    a ≤ (sqrt z).re := by
  have he := congrArg Complex.re (lowerSqrt_square z)
  norm_num [pow_two, Complex.mul_re] at he
  have hR := lowerSqrt_re_nonneg z
  nlinarith [sq_nonneg (sqrt z).im]

lemma cubicEnergy_re_lower {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    (|u| / 2) ^ 2 ≤ (nativeCubic (u : ℂ) ((t : ℂ) * I)).re := by
  have hm : 0 ≤ u ^ 2 * (u / 3 + 3 / 4) :=
    mul_nonneg (sq_nonneg u) (by linarith [hu.1])
  norm_num [nativeCubic, pow_succ, Complex.mul_re, Complex.mul_im]
  nlinarith [sq_abs u]

lemma correction_root_bounds {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    |u| / 2 ≤ ‖cubicPrincipalRoot t u‖ ∧ |u| ≤ ‖quadraticRoot t u‖ ∧
      |u| ≤ ‖cubicPrincipalRoot t u + quadraticRoot t u‖ := by
  have hA : |u| / 2 ≤ (cubicPrincipalRoot t u).re :=
    principal_sqrt_re_lower (cubicEnergy_re_lower hu t)
  have hB : |u| ≤ (quadraticRoot t u).re := by
    apply principal_sqrt_re_lower
    simp [quadraticEnergy, pow_succ, Complex.mul_re]
  have hAn := (le_abs_self (cubicPrincipalRoot t u).re).trans
    (Complex.abs_re_le_norm (cubicPrincipalRoot t u))
  have hBn := (le_abs_self (quadraticRoot t u).re).trans
    (Complex.abs_re_le_norm (quadraticRoot t u))
  have hS := (le_abs_self (cubicPrincipalRoot t u + quadraticRoot t u).re).trans
    (Complex.abs_re_le_norm (cubicPrincipalRoot t u + quadraticRoot t u))
  simp only [Complex.add_re] at hS
  refine ⟨hA.trans hAn, hB.trans hBn, ?_⟩
  linarith [abs_nonneg u]

lemma correction_root_sum_ne_zero {t : ℝ} (ht : 0 < t) (u : ℝ) :
    cubicPrincipalRoot t u + quadraticRoot t u ≠ 0 := by
  have hA : 0 < (cubicPrincipalRoot t u).re :=
    lowerSqrt_re_pos_of_im_pos (by rw [cubicEnergy_im]; exact ht)
  have hB := quadraticRoot_re_gt_abs ht u
  intro he
  have hh := congrArg Complex.re he
  simp only [Complex.add_re, zero_re] at hh
  linarith [abs_nonneg u]

/-- Rationalization is on the same principal roots, not a replacement model. -/
lemma cubicCorrection_rationalized {t : ℝ} (ht : 0 < t) (u : ℝ) :
    cubicCorrection t u = (u : ℂ) ^ 3 /
      (3 * cubicPrincipalRoot t u * quadraticRoot t u *
        (cubicPrincipalRoot t u + quadraticRoot t u)) := by
  have hA := lowerSqrt_square (nativeCubic (u : ℂ) ((t : ℂ) * I))
  change cubicPrincipalRoot t u ^ 2 = _ at hA
  have hB := quadraticRoot_square t u
  have he : cubicPrincipalRoot t u ^ 2 - quadraticRoot t u ^ 2 = (u : ℂ) ^ 3 / 3 := by
    rw [hA, hB]
    unfold nativeCubic quadraticEnergy
    ring
  change 1 / (-cubicPrincipalRoot t u) - 1 / (-quadraticRoot t u) = _
  field_simp [cubicPrincipalRoot_ne_zero ht u, quadraticRoot_ne_zero ht u,
    correction_root_sum_ne_zero ht u]
  linear_combination 3 * he

/-- A real constant dominates the genuine reciprocal difference through u=0. -/
theorem cubicCorrection_bound {t u : ℝ} (ht : 0 < t) (hu : u ∈ Icc (-1 : ℝ) 1) :
    ‖cubicCorrection t u‖ ≤ 1 := by
  by_cases hz : u = 0
  · subst u
    simp [cubicCorrection, scalarReciprocal, scalarRoot, quadraticReciprocal,
      quadraticRoot, quadraticEnergy, nativeCubic]
  have hp := correction_root_bounds hu t
  have h1 : (|u| / 2) * |u| ≤ ‖cubicPrincipalRoot t u‖ * ‖quadraticRoot t u‖ :=
    mul_le_mul hp.1 hp.2.1 (abs_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul h1 hp.2.2 (abs_nonneg u)
    (mul_nonneg (norm_nonneg (cubicPrincipalRoot t u)) (norm_nonneg (quadraticRoot t u)))
  rw [cubicCorrection_rationalized ht, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, norm_mul, norm_mul]
  norm_num only [Complex.norm_ofNat]
  have hden : 0 < 3 * ‖cubicPrincipalRoot t u‖ * ‖quadraticRoot t u‖ *
      ‖cubicPrincipalRoot t u + quadraticRoot t u‖ := by
    have hA := norm_pos_iff.mpr (cubicPrincipalRoot_ne_zero ht u)
    have hB := norm_pos_iff.mpr (quadraticRoot_ne_zero ht u)
    have hS := norm_pos_iff.mpr (correction_root_sum_ne_zero ht u)
    positivity
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (cubicPrincipalRoot t u))
    (norm_nonneg (quadraticRoot t u)))
      (norm_nonneg (cubicPrincipalRoot t u + quadraticRoot t u))]

lemma scalarRoot_imaginary_zero_limit (u : ℝ) :
    Tendsto (fun t : ℝ => scalarRoot ((t : ℂ) * I) u) (𝓝[>] (0 : ℝ))
      (𝓝 (scalarRoot 0 u)) := by
  have hh := (lowerLineRoot_zero_tendsto ((u + 4) / 5)).comp
    lowerContour_imaginary_energy_tendsto_zero
  simpa only [Function.comp_def, ← scalarRoot_eq_lineRoot] using hh

lemma scalarRoot_zero_ne {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hz : u ≠ 0) :
    scalarRoot 0 u ≠ 0 := by
  have hn : nativeCubic (u : ℂ) 0 ≠ 0 := by
    have he : nativeCubic (u : ℂ) 0 = (u : ℂ) ^ 2 * ((u : ℂ) + 3) / 3 := by
      unfold nativeCubic
      ring
    rw [he]
    apply div_ne_zero (mul_ne_zero (pow_ne_zero 2
      (Complex.ofReal_ne_zero.mpr hz)) ?_) (by norm_num)
    intro he
    have hh := congrArg Complex.re he
    norm_num at hh
    linarith [hu.1]
  intro he
  have hh := scalarRoot_square 0 u
  rw [he, zero_pow (by norm_num)] at hh
  exact hn hh.symm

lemma quadraticRoot_zero_limit (u : ℝ) :
    Tendsto (fun t : ℝ => quadraticRoot t u) (𝓝[>] (0 : ℝ)) (𝓝 (quadraticRoot 0 u)) := by
  have hc : Continuous (fun t : ℝ => quadraticEnergy t u) := by unfold quadraticEnergy; fun_prop
  have hs : 0 ≤ (quadraticEnergy 0 u).re := by
    simpa [quadraticEnergy, pow_succ, Complex.mul_re] using mul_self_nonneg u
  simpa only [Function.comp_def, quadraticRoot] using
    (Complex.continuousAt_sqrt (Or.inl hs)).tendsto.comp
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)

lemma cubicCorrection_zero_limit {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun t : ℝ => cubicCorrection t u) (𝓝[>] (0 : ℝ)) (𝓝 (cubicCorrection 0 u)) := by
  by_cases hz : u = 0
  · subst u
    simp [cubicCorrection, scalarReciprocal, scalarRoot, quadraticReciprocal,
      quadraticRoot, quadraticEnergy, nativeCubic]
  have hB : quadraticRoot 0 u ≠ 0 := by
    intro he
    have hh := quadraticRoot_square 0 u
    rw [he, zero_pow (by norm_num)] at hh
    simp only [quadraticEnergy, Complex.ofReal_zero, zero_mul, add_zero] at hh
    exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz)) hh.symm
  have h1 : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) :=
    tendsto_const_nhds
  have hh := (h1.div (scalarRoot_imaginary_zero_limit u) (scalarRoot_zero_ne hu hz)).sub
    (h1.div (quadraticRoot_zero_limit u).neg (neg_ne_zero.mpr hB))
  convert hh using 1 <;> simp [cubicCorrection, scalarReciprocal, quadraticReciprocal]


lemma cubicCorrection_continuous {t : ℝ} (ht : 0 < t) : Continuous (cubicCorrection t) := by
  have hE : Continuous (fun u : ℝ => nativeCubic (u : ℂ) ((t : ℂ) * I)) := by
    unfold nativeCubic
    fun_prop
  have hA : Continuous (fun u : ℝ => cubicPrincipalRoot t u) :=
    continuous_iff_continuousAt.mpr fun u =>
      (Complex.continuousAt_sqrt (Or.inr (by rw [cubicEnergy_im]; exact ht.ne'))).comp
        (f := fun u : ℝ => nativeCubic (u : ℂ) ((t : ℂ) * I)) hE.continuousAt
  exact (continuous_const.div hA.neg (fun u => neg_ne_zero.mpr
    (cubicPrincipalRoot_ne_zero ht u))).sub (quadraticReciprocal_continuous ht)

theorem cubicCorrection_integral_zero_limit :
    Tendsto (fun t : ℝ => ∫ u : ℝ in (-1 : ℝ)..1, cubicCorrection t u) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : ℝ in (-1 : ℝ)..1, cubicCorrection 0 u)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      ((cubicCorrection_continuous ht).intervalIntegrable
        (μ := volume) (-1) 1).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Eventually.of_forall fun u hu => cubicCorrection_bound ht (by
      simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using uIoc_subset_uIcc hu)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u hu => cubicCorrection_zero_limit (by
      simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using uIoc_subset_uIcc hu)

end WP.Analysis.PainleveReciprocalRenormalization
