import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualLowerFlatnessConnection

/-! Actual reverse phase identification, uniformly on exact closed spectral cones. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveSpectralConeActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainlevePhaseInverseActual PainleveRayActual
open PainleveRayColumnActual PainleveVerticalActual PainleveCommonColumnActual PainleveLowerActual
open scoped Topology NNReal Matrix.Norms.Elementwise

def coneRootUnit (φ : ℝ) : ℂ := Complex.exp (I * ((φ / 2 : ℝ) : ℂ))
def conePhase (e : ℂ) (φ : ℝ) : ℂ :=
  (4 / 5 : ℂ) * coneRootUnit φ ^ 5 + e * coneRootUnit φ

def spectralConeRay (r φ : ℝ) : ℂ := (r : ℂ) * Complex.exp (I * (φ : ℂ))

lemma coneRootUnit_norm (φ : ℝ) : ‖coneRootUnit φ‖ = 1 := by
  simp [coneRootUnit, Complex.norm_exp, Complex.mul_re]

lemma coneRootUnit_ne_zero (φ : ℝ) : coneRootUnit φ ≠ 0 :=
  Complex.exp_ne_zero _

lemma coneRootUnit_fifth (φ : ℝ) :
    coneRootUnit φ ^ 5 = Complex.exp (I * ((5 * φ / 2 : ℝ) : ℂ)) := by
  rw [coneRootUnit, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma conePhase_zero_slit {φ : ℝ} (hφ : |φ| < 2 * Real.pi / 5) :
    conePhase 0 φ ∈ slitPlane := by
  have hlo : -Real.pi < (I * ((5 * φ / 2 : ℝ) : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    linarith [(abs_lt.mp hφ).1]
  have hhi : (I * ((5 * φ / 2 : ℝ) : ℂ)).im < Real.pi := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    linarith [(abs_lt.mp hφ).2]
  have he : (coneRootUnit φ ^ 5) ∈ slitPlane := by
    rw [coneRootUnit_fifth]
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_, Complex.exp_ne_zero _⟩
    have hh := congrArg Complex.im (Complex.log_exp hlo hhi.le)
    rw [Complex.log_im] at hh
    linarith
  simpa only [conePhase, zero_mul, add_zero] using
    (show (4 / 5 : ℂ) * coneRootUnit φ ^ 5 ∈ slitPlane from by
      rcases he with h | h
      · left; simpa using mul_pos (by norm_num : (0 : ℝ) < 4 / 5) h
      · right; simpa using mul_ne_zero (by norm_num : (4 / 5 : ℝ) ≠ 0) h)

lemma conePhase_zero_scale {φ : ℝ} (hφ : |φ| < 2 * Real.pi / 5) :
    phaseScale (conePhase 0 φ) = coneRootUnit φ := by
  have hlo : -Real.pi < (I * ((5 * φ / 2 : ℝ) : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    linarith [(abs_lt.mp hφ).1]
  have hhi : (I * ((5 * φ / 2 : ℝ) : ℂ)).im ≤ Real.pi := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    linarith [(abs_lt.mp hφ).2]
  have hs : (5 / 4 : ℂ) * conePhase 0 φ = coneRootUnit φ ^ 5 := by
    dsimp [conePhase]
    ring
  rw [phaseScale, hs, coneRootUnit_fifth,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp hlo hhi]
  rw [coneRootUnit]
  congr 1
  push_cast
  ring

lemma cone_candidate_equation (e : ℂ) (φ : ℝ) (hw : conePhase e φ ≠ 0) :
    (coneRootUnit φ / phaseScale (conePhase e φ)) ^ 5 +
      phaseEpsilon e (conePhase e φ) *
        (coneRootUnit φ / phaseScale (conePhase e φ)) = 1 := by
  have he : phaseScale (conePhase e φ) ^ 5 = coneRootUnit φ ^ 5 +
      (5 / 4 : ℂ) * e * coneRootUnit φ := by
    rw [phaseScale_pow, conePhase]
    ring
  have hs := phaseScale_ne_zero hw
  unfold phaseEpsilon
  field_simp
  linear_combination -4 * he

lemma conePhase_continuous : Continuous (fun p : ℂ × ℝ => conePhase p.1 p.2) := by
  unfold conePhase coneRootUnit
  fun_prop

lemma conePhase_local_root {φ : ℝ} (hφ : |φ| < 2 * Real.pi / 5) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 (0, φ), conePhase p.1 p.2 ∈ slitPlane ∧
      phaseRoot p.1 (conePhase p.1 p.2) = coneRootUnit p.2 := by
  have hV := conePhase_continuous.continuousAt (x := (0, φ))
  have hS : ContinuousAt (fun p : ℂ × ℝ => phaseScale (conePhase p.1 p.2)) (0, φ) :=
    (phaseScale_analytic_slit (conePhase_zero_slit hφ)).continuousAt.comp
      (f := fun p : ℂ × ℝ => conePhase p.1 p.2) (x := (0, φ)) hV
  have hU : ContinuousAt (fun p : ℂ × ℝ => coneRootUnit p.2) (0, φ) := by
    unfold coneRootUnit
    fun_prop
  have hE : ContinuousAt (fun p : ℂ × ℝ => phaseEpsilon p.1 (conePhase p.1 p.2)) (0, φ) := by
    unfold phaseEpsilon
    exact (continuous_fst.continuousAt.const_mul (5 / 4 : ℂ)).div (hS.pow 4)
      (pow_ne_zero 4 (by rw [conePhase_zero_scale hφ]; exact coneRootUnit_ne_zero φ))
  have hQ := hU.div hS (by rw [conePhase_zero_scale hφ]; exact coneRootUnit_ne_zero φ)
  have hData : Tendsto (fun p : ℂ × ℝ =>
      (phaseEpsilon p.1 (conePhase p.1 p.2), coneRootUnit p.2 / phaseScale (conePhase p.1 p.2)))
      (𝓝 (0, φ)) (𝓝 (0, 1)) := by
    convert! (hE.prodMk hQ).tendsto using 1
    simp [phaseEpsilon, conePhase_zero_scale hφ, coneRootUnit_ne_zero]
  have hu := quinticBranch_eventually_unique.filter_mono hData
  have hslit := hV.eventually (isOpen_slitPlane.mem_nhds (conePhase_zero_slit hφ))
  filter_upwards [hu, hslit] with p hp hs
  refine ⟨hs, ?_⟩
  have hh := hp (cone_candidate_equation p.1 p.2 (slitPlane_ne_zero hs))
  rw [phaseRoot, hh, mul_div_cancel₀ _ (phaseScale_ne_zero (slitPlane_ne_zero hs))]

lemma exists_uniform_cone_root {δ : ℝ} (hδ : 0 < δ) (_hδπ : δ < Real.pi / 5) :
    ∃ d : ℝ, 0 < d ∧ ∀ e : ℂ, ‖e‖ < d →
      ∀ φ ∈ Icc (-2 * Real.pi / 5 + δ) (2 * Real.pi / 5 - δ),
        conePhase e φ ∈ slitPlane ∧ phaseRoot e (conePhase e φ) = coneRootUnit φ := by
  have hh : ∀ᶠ e : ℂ in 𝓝 0,
      ∀ φ ∈ Icc (-2 * Real.pi / 5 + δ) (2 * Real.pi / 5 - δ),
        conePhase e φ ∈ slitPlane ∧ phaseRoot e (conePhase e φ) = coneRootUnit φ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro φ hφ
    exact conePhase_local_root (abs_lt.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
  obtain ⟨d, hd, hs⟩ := Metric.mem_nhds_iff.mp hh
  exact ⟨d, hd, fun e he => hs (by simpa only [mem_ball, dist_zero_right] using he)⟩

lemma coneRootUnit_square (φ : ℝ) : coneRootUnit φ ^ 2 = Complex.exp (I * (φ : ℂ)) := by
  rw [coneRootUnit, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma coneRootUnit_re_pos {φ : ℝ} (hφ : |φ| < 2 * Real.pi / 5) :
    0 < (coneRootUnit φ).re := by
  have hh : φ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [(abs_lt.mp hφ).1, (abs_lt.mp hφ).2, Real.pi_pos]
  simpa [coneRootUnit, Complex.exp_re] using Real.cos_pos_of_mem_Ioo hh

lemma cone_square_theta (x : ℂ) {t φ : ℝ} (ht : 0 < t)
    (hφ : |φ| < 2 * Real.pi / 5) :
    infinityTheta x (((t : ℂ) * coneRootUnit φ) ^ 2) =
      ((t ^ 5 : ℝ) : ℂ) * conePhase (x / (t : ℂ) ^ 4) φ := by
  have hre : 0 < ((t : ℂ) * coneRootUnit φ).re := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_pos ht (coneRootUnit_re_pos hφ)
  rw [infinityTheta_root_form, branchRoot_square_of_re_pos hre, Complex.ofReal_pow]
  unfold conePhase
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp

lemma phaseScale_positive_scale {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ≠ 0) :
    phaseScale (((t ^ 5 : ℝ) : ℂ) * w) = (t : ℂ) * phaseScale w := by
  rw [phaseScale, show (5 / 4 : ℂ) * (((t ^ 5 : ℝ) : ℂ) * w) =
    ((t ^ 5 : ℝ) : ℂ) * ((5 / 4 : ℂ) * w) by ring,
    ofReal_mul_cpow (pow_pos ht 5) (mul_ne_zero (by norm_num) hw),
    Complex.ofReal_pow, positive_fifth_cpow ht]
  rfl

lemma phaseEpsilon_positive_scale (x : ℂ) {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ≠ 0) :
    phaseEpsilon x (((t ^ 5 : ℝ) : ℂ) * w) = phaseEpsilon (x / (t : ℂ) ^ 4) w := by
  rw [phaseEpsilon, phaseEpsilon, phaseScale_positive_scale ht hw]
  field_simp

lemma phaseRoot_positive_scale (x : ℂ) {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ≠ 0) :
    phaseRoot x (((t ^ 5 : ℝ) : ℂ) * w) =
      (t : ℂ) * phaseRoot (x / (t : ℂ) ^ 4) w := by
  rw [phaseRoot, phaseEpsilon_positive_scale x ht hw, phaseScale_positive_scale ht hw,
    phaseRoot, mul_assoc]

lemma cone_parameter_tendsto (x : ℂ) :
    Tendsto (fun t : ℝ => x / (t : ℂ) ^ 4) atTop (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : 4 ≠ 0), mul_zero] using
    (hi.pow 4).const_mul x

/-- The original inverse branch is a genuine reverse inverse on every indicated closed cone. -/
theorem actualPhaseInverse_closed_cone_eventually (x : ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδπ : δ < Real.pi / 5) :
    ∀ᶠ r : ℝ in atTop,
      ∀ φ ∈ Icc (-2 * Real.pi / 5 + δ) (2 * Real.pi / 5 - δ),
        actualPhaseInverse x (infinityTheta x (spectralConeRay r φ)) = spectralConeRay r φ := by
  obtain ⟨d, hd, hs⟩ := exists_uniform_cone_root hδ hδπ
  have he := (cone_parameter_tendsto x).eventually
    (Metric.ball_mem_nhds (0 : ℂ) hd)
  have ht : ∀ᶠ t : ℝ in atTop,
      ∀ φ ∈ Icc (-2 * Real.pi / 5 + δ) (2 * Real.pi / 5 - δ),
        actualPhaseInverse x (infinityTheta x (((t : ℂ) * coneRootUnit φ) ^ 2)) =
          ((t : ℂ) * coneRootUnit φ) ^ 2 := by
    filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with t he ht
    intro φ hφ
    have ha : |φ| < 2 * Real.pi / 5 :=
      abs_lt.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hh := hs (x / (t : ℂ) ^ 4) (by simpa only [mem_ball, dist_zero_right] using he) φ hφ
    rw [cone_square_theta x ht ha, actualPhaseInverse,
      phaseRoot_positive_scale x ht (slitPlane_ne_zero hh.1), hh.2]
  have hr := ht.filter_mono Real.tendsto_sqrt_atTop
  filter_upwards [hr, eventually_ge_atTop (0 : ℝ)] with r hr hr0
  intro φ hφ
  have hh := hr φ hφ
  have heq : ((Real.sqrt r : ℂ) * coneRootUnit φ) ^ 2 = spectralConeRay r φ := by
    rw [mul_pow, coneRootUnit_square, ← Complex.ofReal_pow, Real.sq_sqrt hr0]
    rfl
  simpa only [heq] using hh

end WP.Analysis.PainleveSpectralConeActual
