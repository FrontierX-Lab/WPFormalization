import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalPeriodNonvanishing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The same original J and Jhat give a genuine local Schwarz coordinate on
Omega. Only its local inverse and near-zero actual upper trace are asserted;
no global univalence, full-H geometry or beta1 bound is claimed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveOriginalSchwarz
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveNativeSmallCircle
open scoped Topology

def originalSchwarzMap (s : ℂ) : ℂ := actualHatPeriod s / positiveNote9Period s

lemma originalSchwarz_analytic : AnalyticOnNhd ℂ originalSchwarzMap note9FullDomain :=
  fun s hs => (actualHatPeriod_analytic s hs).div (originalJ_analytic s hs)
    (originalJ_ne_zero hs)

/-- The literal quotient rule uses W=J*Jhat'-J'*J, including its exact factor. -/
theorem originalSchwarz_hasDerivAt {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt originalSchwarzMap
      (-24 * (Real.pi : ℂ) * I / (5 * positiveNote9Period s ^ 2)) s := by
  have hJ := (originalJ_analytic s hs).differentiableAt.hasDerivAt
  have hH := (actualHatPeriod_analytic s hs).differentiableAt.hasDerivAt
  have hn := originalJ_ne_zero hs
  have hw := originalHatWronskian_value hs
  have he : deriv actualHatPeriod s * positiveNote9Period s -
      actualHatPeriod s * deriv positiveNote9Period s = -24 * (Real.pi : ℂ) * I / 5 := by
    unfold originalHatWronskian at hw
    linear_combination hw
  convert hH.div hJ hn using 1
  · rfl
  · rw [he]
    field_simp

theorem originalSchwarz_deriv {s : ℂ} (hs : s ∈ note9FullDomain) :
    deriv originalSchwarzMap s = -24 * (Real.pi : ℂ) * I / (5 * positiveNote9Period s ^ 2) :=
  (originalSchwarz_hasDerivAt hs).deriv

theorem originalSchwarz_deriv_ne_zero {s : ℂ} (hs : s ∈ note9FullDomain) :
    deriv originalSchwarzMap s ≠ 0 := by
  rw [originalSchwarz_deriv hs]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (originalJ_ne_zero hs)))

/-- A true analytic local inverse, with both ordinary neighborhood identities. -/
theorem originalSchwarz_local_inverse {s : ℂ} (hs : s ∈ note9FullDomain) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (originalSchwarzMap s) ∧
      (∀ᶠ z in 𝓝 s, g (originalSchwarzMap z) = z) ∧
      (∀ᶠ w in 𝓝 (originalSchwarzMap s), originalSchwarzMap (g w) = w) := by
  let h := originalSchwarz_analytic s hs
  let hn := originalSchwarz_deriv_ne_zero hs
  let g := h.hasStrictDerivAt.localInverse originalSchwarzMap (deriv originalSchwarzMap s) s hn
  refine ⟨g, h.analyticAt_localInverse hn, ?_, ?_⟩
  · exact HasStrictDerivAt.eventually_left_inverse h.hasStrictDerivAt hn
  · exact HasStrictDerivAt.eventually_right_inverse h.hasStrictDerivAt hn

lemma originalJ_zero : positiveNote9Period 0 = (-24 / 5 : ℂ) := by
  have h0 : (0 : ℂ) ∈ originalClosedDomain := by norm_num [originalClosedDomain]
  have hsub : lowerContourDomain ⊆ originalClosedDomain :=
    fun s hs => originalOpen_subset_closed (note9Small_subset_full hs)
  have hc := ((originalJ_continuousOn_closed 0 h0).mono hsub).tendsto
  have : NeBot (𝓝[lowerContourDomain] (0 : ℂ)) :=
    lowerContour_imaginary_energy_tendsto_zero.neBot
  have he : Tendsto positiveNote9Period (𝓝[lowerContourDomain] (0 : ℂ))
      (𝓝 (-24 / 5 : ℂ)) :=
    by
      apply nativeLowerContourPeriod_zero_limit_value.congr'
      filter_upwards [self_mem_nhdsWithin] with q hq
      rw [positiveNote9Period_eq]
      exact (nativeNote9CWPeriod_eq hq).symm
  exact tendsto_nhds_unique hc he

/-- The upper trace is the actual small-circle germ divided by the same
literal J. Its identification with the original quotient is proved below. -/
def originalSchwarzUpperTrace (x : ℝ) : ℂ :=
  nativeSmallCirclePeriod (x : ℂ) / positiveNote9Period (x : ℂ)

lemma originalJ_real_continuousAt_zero :
    ContinuousAt (fun x : ℝ => positiveNote9Period (x : ℂ)) 0 := by
  have hc := (originalJ_continuousOn_closed 0
    (by norm_num [originalClosedDomain])).tendsto
  have hr : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 (0 : ℝ))
      (𝓝[originalClosedDomain] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with x hx
      have hn : |x| < 1 := by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
      exact ⟨by norm_num, by simpa using hn.le.trans (by norm_num : (1 : ℝ) ≤ 21 / 4)⟩
  exact hc.comp hr

lemma smallCircle_real_normalized_limit :
    Tendsto (fun x : ℝ => nativeSmallCirclePeriod (x : ℂ) / (x : ℂ)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((Real.pi : ℂ) * I)) := by
  have hh := nativeSmallCirclePeriod_zero_hasDerivAt.comp_ofReal.tendsto_slope_zero
  convert hh using 1
  funext x
  simp [nativeSmallCirclePeriod_zero, Complex.real_smul, div_eq_mul_inv, mul_comm]

/-- The normalization and side sign come from the actual contour germs. -/
theorem originalSchwarz_trace_normalized_limit :
    Tendsto (fun x : ℝ => originalSchwarzUpperTrace x / (x : ℂ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (-5 * (Real.pi : ℂ) * I / 24)) := by
  have hJ : Tendsto (fun x : ℝ => positiveNote9Period (x : ℂ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (positiveNote9Period 0)) :=
    originalJ_real_continuousAt_zero.tendsto.mono_left nhdsWithin_le_nhds
  rw [originalJ_zero] at hJ
  have hh := smallCircle_real_normalized_limit.div hJ (by norm_num : (-24 / 5 : ℂ) ≠ 0)
  convert hh using 1
  · funext x
    dsimp [originalSchwarzUpperTrace]
    simp only [div_eq_mul_inv]
    ring
  · ring


/-- This is the actual upper trace of the original quotient, including real
points on either side of zero. No raw totalized Jhat value is read on its cut. -/
theorem originalSchwarz_upper_trace {x : ℝ} (hx : |x| < 1 / 20000) :
    Tendsto originalSchwarzMap (𝓝[note9FullDomain] (x : ℂ))
      (𝓝 (originalSchwarzUpperTrace x)) := by
  have hxC : (x : ℂ) ∈ originalClosedDomain := by
    refine ⟨by norm_num, ?_⟩
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hx.le.trans
      (by norm_num : (1 / 20000 : ℝ) ≤ 21 / 4)
  have hxS : (x : ℂ) ∈ smallCircleDomain := by
    change ‖(x : ℂ)‖ < 1 / 6
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hx.trans
      (by norm_num : (1 / 20000 : ℝ) < 1 / 6)
  have hJ := ((originalJ_continuousOn_closed (x : ℂ) hxC).mono originalOpen_subset_closed).tendsto
  have hH : Tendsto actualHatPeriod (𝓝[note9FullDomain] (x : ℂ))
      (𝓝 (nativeSmallCirclePeriod (x : ℂ))) := by
    have hc := (nativeSmallCirclePeriod_analytic _ hxS).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := note9FullDomain))
    have hn : ∀ᶠ q : ℂ in 𝓝 (x : ℂ), ‖q‖ < 1 / 10000 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by
        change ‖(x : ℂ)‖ < 1 / 10000
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hx.trans
          (by norm_num : (1 / 20000 : ℝ) < 1 / 10000))
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with q hq hqn
    exact (actualHatPeriod_eq_smallCircle ⟨hq.1, hqn⟩).symm
  exact hH.div hJ (originalJ_ne_zero_closed hxC)

/-- On the actual upper bank, the imaginary part has the original two opposite
near-zero signs. This is a local boundary result, not global Schwarz geometry. -/
theorem originalSchwarz_trace_im_sign : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 20000 ∧
    ∀ x : ℝ, |x| < η →
      (0 < x → (originalSchwarzUpperTrace x).im < 0) ∧
      (x < 0 → 0 < (originalSchwarzUpperTrace x).im) := by
  have hneg : (-5 * (Real.pi : ℂ) * I / 24).im < 0 := by
    norm_num [Complex.mul_im, Complex.mul_re]
    nlinarith [Real.pi_pos]
  have hlim := originalSchwarz_trace_normalized_limit
  have hIm : Tendsto (fun x : ℝ => (originalSchwarzUpperTrace x / (x : ℂ)).im)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-5 * (Real.pi : ℂ) * I / 24).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hlim
  have hevent : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      (originalSchwarzUpperTrace x / (x : ℂ)).im < 0 :=
    hIm.eventually (eventually_lt_nhds hneg)
  obtain ⟨δ, hδ, hδprop⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hevent)
  refine ⟨min δ (1 / 20000), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro x hx
  have hxδ : dist x 0 < δ := by
    simpa only [dist_zero_right, Real.norm_eq_abs] using hx.trans_le (min_le_left _ _)
  constructor
  · intro hxpos
    have hh := hδprop hxδ (by simpa using hxpos.ne')
    rw [Complex.div_ofReal_im] at hh
    rcases div_neg_iff.mp hh with ha | ha
    · linarith [ha.2]
    · exact ha.1
  · intro hxneg
    have hh := hδprop hxδ (by simpa using hxneg.ne)
    rw [Complex.div_ofReal_im] at hh
    rcases div_neg_iff.mp hh with ha | ha
    · exact ha.1
    · linarith [ha.2]

end WP.Analysis.PainleveOriginalSchwarz
