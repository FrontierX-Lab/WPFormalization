import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Geometry.CayleyAreaChange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.WP.Proof.Local.Representation.FrameRooting
import Papers.WP.Proof.Geometry.HyperbolicAxis
import Math.Geometry.HyperbolicCayley
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Module
import Papers.WP.Proof.Analysis.Cohomology.DiskPolarIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.WP.Proof.Spectral.Huang.AmbientSource.UniformAbelKernel
import Papers.WP.Proof.Local.TupleIntegral.FrameHaarCoordinates
import Papers.WP.Proof.Local.T0.PSLPositiveFrame
import Math.Geometry.PoincareAreaBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Papers.WP.Proof.Local.ConformalWitness.NativeGeodesicFlow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PhysicalContinuousMultiplier
import Papers.WP.Proof.Geometry.DirichletArea



noncomputable section
set_option autoImplicit false

open MeasureTheory Metric Set
open scoped UpperHalfPlane NNReal ENNReal
open WP.Geometry.HyperbolicArea WP.Geometry.HyperbolicBoundary

namespace WP.V5.AmbientSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The physical area integral on a measurable region in the actual upper
half-plane, expressed in its original complex coordinate. -/
theorem integral_upperHalfPlane_eq_complex (F : ℍ → E) {S : Set ℍ} (hS : MeasurableSet S) :
    (∫ z in S, F z) = ∫ z in UpperHalfPlane.coe '' S,
      (1 / z.im ^ 2) • F (UpperHalfPlane.ofComplex z) := by
  let G (z : ℂ) : E := (1 / z.im ^ 2) • F (UpperHalfPlane.ofComplex z)
  let density (z : ℍ) : ℝ≥0 := (1 / ‖z.im‖₊) ^ 2
  have hDensity : Measurable density :=
    (measurable_const.div UpperHalfPlane.continuous_im.measurable.nnnorm).pow_const 2
  have hDef : (volume : Measure ℍ) =
      ((volume : Measure ℂ).comap UpperHalfPlane.coe).withDensity (fun z => density z) := by
    rw [UpperHalfPlane.volume_def]
    congr 1
    funext z
    simp only [density, Real.nnnorm_of_nonneg z.im_pos.le]
  have hMap : MeasurePreserving UpperHalfPlane.coe ((volume : Measure ℂ).comap UpperHalfPlane.coe)
      ((volume : Measure ℂ).restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hImage := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS
  have hPull : (∫ z in S, G (z : ℂ) ∂(volume : Measure ℂ).comap UpperHalfPlane.coe) =
      ∫ z in UpperHalfPlane.coe '' S, G z := by
    rw [← hMap.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe G S,
      Measure.restrict_restrict hImage,
      inter_eq_self_of_subset_left (image_subset_range _ _)]
  rw [hDef, setIntegral_withDensity_eq_setIntegral_smul hDensity _ hS, ← hPull]
  apply setIntegral_congr_fun hS
  intro z _
  simp only [G, density, UpperHalfPlane.ofComplex_apply, UpperHalfPlane.coe_im, NNReal.smul_def,
    NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, coe_nnnorm, Real.norm_eq_abs,
    abs_of_pos z.im_pos, div_pow, one_pow]

/-- The original Cayley Jacobian as a Bochner change of variables, using
the same hyperbolic area measure as the trace kernel. -/
theorem integral_ball_I_eq_cayley_disk (F : ℍ → E) (T : ℝ) :
    (∫ z in ball UpperHalfPlane.I T, F z) =
      ∫ w in ball (0 : ℂ) (Real.tanh (T / 2)),
        (4 / (1 - ‖w‖ ^ 2) ^ 2) • F (UpperHalfPlane.ofComplex (inverseCayley w)) := by
  rw [integral_upperHalfPlane_eq_complex F measurableSet_ball, ← inverseCayley_image_ball]
  have hNorm (w : ℂ) (hw : w ∈ ball (0 : ℂ) (Real.tanh (T / 2))) : ‖w‖ < 1 :=
    (show ‖w‖ < Real.tanh (T / 2) by simpa only [mem_ball, dist_zero_right] using hw).trans
      (Real.tanh_lt_one _)
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ) measurableSet_ball
    (fun w hw => (hasFDerivAt_inverseCayley w
      (one_sub_ne_zero_of_norm_lt_one w (hNorm w hw))).hasFDerivWithinAt)
    (inverseCayley_injOn_ball _ (Real.tanh_lt_one _).le)]
  apply setIntegral_congr_fun measurableSet_ball
  intro w hw
  change |(inverseCayleyFDeriv w).det| •
      ((1 / (inverseCayley w).im ^ 2) • F (UpperHalfPlane.ofComplex (inverseCayley w))) =
    (4 / (1 - ‖w‖ ^ 2) ^ 2) • F (UpperHalfPlane.ofComplex (inverseCayley w))
  rw [smul_smul, inverseCayley_density_jacobian w (hNorm w hw)]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open scoped _root_.Topology

namespace WP.V5.AmbientSpectral

/-- A radial point of hyperbolic distance t has this Euclidean radius in
the unit disk based at its centre. -/
def poincarePolarRadius (t : ℝ) : ℝ :=
  (Real.exp t - 1) / (Real.exp t + 1)

def poincarePolarScale (t : ℝ) : ℝ :=
  (1 - (poincarePolarRadius t) ^ 2) / 2

theorem poincarePolarRadius_pos {t : ℝ} (ht : 0 < t) : 0 < poincarePolarRadius t := by
  unfold poincarePolarRadius
  have hp : 1 < Real.exp t := by simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr ht)
  exact div_pos (sub_pos.mpr hp) (by positivity)

theorem poincarePolarRadius_lt_one (t : ℝ) : poincarePolarRadius t < 1 := by
  unfold poincarePolarRadius
  apply (div_lt_iff₀ (by positivity : 0 < Real.exp t + 1)).2
  linarith

theorem poincarePolarScale_pos {t : ℝ} (ht : 0 < t) : 0 < poincarePolarScale t := by
  unfold poincarePolarScale
  have h₀ := poincarePolarRadius_pos ht
  have h₁ := poincarePolarRadius_lt_one t
  have h₂ := mul_pos (sub_pos.mpr h₁) (by linarith : 0 < 1 + poincarePolarRadius t)
  exact div_pos (by linarith) (by norm_num)

theorem hasDerivAt_poincarePolarRadius (t : ℝ) :
    HasDerivAt poincarePolarRadius (poincarePolarScale t) t := by
  have h := ((Real.hasDerivAt_exp t).sub_const 1).div ((Real.hasDerivAt_exp t).add_const 1)
    (by positivity : Real.exp t + 1 ≠ 0)
  convert h using 1
  all_goals first
    | rfl
    | unfold poincarePolarScale poincarePolarRadius
      field_simp [show Real.exp t + 1 ≠ 0 by positivity]
      ring

theorem hasDerivAt_poincarePolarScale (t : ℝ) :
    HasDerivAt poincarePolarScale (-(poincarePolarRadius t) * poincarePolarScale t) t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).sub
    ((hasDerivAt_poincarePolarRadius t).pow 2)).div_const 2
  convert h using 1
  all_goals first
    | rfl
    | funext x
      simp [poincarePolarScale, div_eq_mul_inv]
    | ring

theorem sinh_mul_poincarePolarScale (t : ℝ) :
    Real.sinh t * poincarePolarScale t = poincarePolarRadius t := by
  rw [Real.sinh_eq, Real.exp_neg]
  unfold poincarePolarScale poincarePolarRadius
  field_simp [(Real.exp_pos t).ne', show Real.exp t + 1 ≠ 0 by positivity]
  <;> ring

theorem two_mul_cosh_mul_poincarePolarRadius (t : ℝ) :
    2 * Real.cosh t * poincarePolarRadius t =
      Real.sinh t * (1 + (poincarePolarRadius t) ^ 2) := by
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  unfold poincarePolarRadius
  field_simp [(Real.exp_pos t).ne', show Real.exp t + 1 ≠ 0 by positivity]
  <;> ring

/-- The radial, first-derivative and angular coefficients in the disk's
conformal Laplacian agree with the corresponding hyperbolic polar
coefficients after using the actual radius parameter. -/
theorem poincarePolar_radial_coefficients {t : ℝ} (ht : 0 < t) (f_rr f_r f_θθ : ℝ) :
    let r := poincarePolarRadius t
    let L := poincarePolarScale t
    let s := Real.sinh t
    L ^ 2 * (f_rr + f_r / r + f_θθ / r ^ 2) =
      L ^ 2 * f_rr - r * L * f_r + (Real.cosh t / s) * (L * f_r) + f_θθ / s ^ 2 := by
  intro r L s
  have hr : r ≠ 0 := (poincarePolarRadius_pos ht).ne'
  have hs : s ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
  have hSL : s * L = r := sinh_mul_poincarePolarScale t
  have hCos : 2 * Real.cosh t * r = s * (1 + r ^ 2) :=
    two_mul_cosh_mul_poincarePolarRadius t
  have hL : 2 * L = 1 - r ^ 2 := by
    change 2 * ((1 - r ^ 2) / 2) = 1 - r ^ 2
    ring
  have hRatio : L / r = 1 / s := (div_eq_div_iff hr hs).2 (by linarith [hSL])
  have hFirst : Real.cosh t / s - r = L / r := by
    apply (sub_eq_iff_eq_add).2
    field_simp [hr, hs]
    linear_combination hCos / 2 - s * hL / 2
  have hAngle : L ^ 2 / r ^ 2 = 1 / s ^ 2 := by
    rw [← div_pow, hRatio, div_pow, one_pow]
  calc
    _ = L ^ 2 * f_rr + (L / r) * (L * f_r) + (L ^ 2 / r ^ 2) * f_θθ := by ring
    _ = _ := by
      rw [← hFirst, hAngle]
      ring

theorem cosh_sub_poincarePolarRadius_mul_sinh (t : ℝ) :
    Real.cosh t - poincarePolarRadius t * Real.sinh t = 1 := by
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  unfold poincarePolarRadius
  field_simp [(Real.exp_pos t).ne', show Real.exp t + 1 ≠ 0 by positivity]
  <;> ring

open Filter
open scoped _root_.Topology

/-- The second radial derivative after substituting the actual
hyperbolic radius, in any real normed-space target. -/
theorem hasDerivAt_radial_deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {t : ℝ} {d₂ : E}
    (hF : ∀ᶠ r in 𝓝 (poincarePolarRadius t), DifferentiableAt ℝ F r)
    (hTwo : HasDerivAt (deriv F) d₂ (poincarePolarRadius t)) :
    HasDerivAt (deriv (F ∘ poincarePolarRadius))
      ((-(poincarePolarRadius t) * poincarePolarScale t) • deriv F (poincarePolarRadius t) +
        (poincarePolarScale t) ^ 2 • d₂) t := by
  have hρ := hasDerivAt_poincarePolarRadius t
  have hC := (hasDerivAt_poincarePolarScale t).smul (hTwo.scomp t hρ)
  have hForm : deriv (F ∘ poincarePolarRadius) =ᶠ[𝓝 t]
      fun s => poincarePolarScale s • deriv F (poincarePolarRadius s) := by
    filter_upwards [hρ.continuousAt.tendsto.eventually hF] with s hs
    exact (hs.hasDerivAt.scomp s (hasDerivAt_poincarePolarRadius s)).deriv
  simpa only [Function.comp_apply, smul_smul, ← pow_two, add_comm] using
    hC.congr_of_eventuallyEq hForm

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter
open scoped _root_.Topology

namespace WP.V5.AmbientSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rotating the two real coordinate directions leaves the trace of a
continuous real bilinear form unchanged. -/
theorem polar_hessian_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] E) (e : ℂ) (he : ‖e‖ = 1) :
    B e e + B (Complex.I * e) (Complex.I * e) = B 1 1 + B Complex.I Complex.I := by
  let a := e.re
  let b := e.im
  have hePart : e = a • (1 : ℂ) + b • Complex.I := by
    apply Complex.ext <;> simp [a, b]
  have hNormal : Complex.I * e = (-b) • (1 : ℂ) + a • Complex.I := by
    apply Complex.ext <;> simp [a, b, Complex.mul_re, Complex.mul_im]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    change e.re ^ 2 + e.im ^ 2 = 1
    simp only [pow_two]
    rw [← Complex.normSq_apply, ← Complex.sq_norm, he]
    norm_num
  rw [congrArg (fun z => B z z) hNormal, congrArg (fun z => B z z) hePart]
  calc
    _ = (a ^ 2 + b ^ 2) • (B 1 1 + B Complex.I Complex.I) := by
      simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      module
    _ = _ := by rw [hab, one_smul]

/-- The second derivative on a real-parameter curve separates the ambient
real Hessian and the acceleration of the actual curve. -/
theorem hasDerivAt_deriv_comp_polar_curve {f : ℂ → E} {γ γ' : ℝ → ℂ} {t : ℝ} {v : ℂ}
    {B : ℂ →L[ℝ] ℂ →L[ℝ] E}
    (hγ : ∀ᶠ s in 𝓝 t, HasDerivAt γ (γ' s) s) (hγ' : HasDerivAt γ' v t)
    (hf : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f (γ s))
    (hB : HasFDerivAt (fderiv ℝ f) B (γ t)) :
    HasDerivAt (deriv (f ∘ γ)) (B (γ' t) (γ' t) + (fderiv ℝ f (γ t)) v) t := by
  have hD := (hB.comp_hasDerivAt t hγ.self_of_nhds).clm_apply hγ'
  apply hD.congr_of_eventuallyEq
  filter_upwards [hγ, hf] with s hs hfs
  exact ((hfs.hasFDerivAt).comp_hasDerivAt s hs).deriv

/-- The actual complex circle used for hyperbolic polar directions. -/
def poincarePolarDirection (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem norm_poincarePolarDirection (θ : ℝ) : ‖poincarePolarDirection θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

theorem hasDerivAt_poincarePolarDirection (θ : ℝ) :
    HasDerivAt poincarePolarDirection (Complex.I * poincarePolarDirection θ) θ := by
  have hGen := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id θ)
  have hArg : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I θ := by
    simpa only [Function.comp_apply, id_eq, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
      using hGen.mul_const Complex.I
  have h := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hArg
  change HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
    (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ at h
  exact h

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.Representation

namespace WP.V5.AmbientSpectral

/-- The actual unit-speed vertical geodesic has the given real Cayley
radius, with the original Cayley normalization at the point i. -/
theorem cayley_axis_polarRadius (t : ℝ) :
    cayley (axis t) = (poincarePolarRadius t : ℂ) := by
  have hAxis : ((axis t : ℍ) : ℂ) = Complex.I * (Real.exp t : ℂ) := by
    apply Complex.ext <;> simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, axis_re, axis_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero]
  have h₀ := cayley_denominator_ne_zero (axis t)
  rw [hAxis] at h₀
  have h₁ : (Real.exp t : ℂ) + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hr
    linarith [Real.exp_pos t]
  unfold cayley poincarePolarRadius
  rw [hAxis, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [h₀, h₁]
  <;> ring

/-- In the actual Cayley coordinate, the original SL rotation about i is
multiplication by the circular direction at twice its frame angle. -/
theorem cayley_actual_rotation (θ : ℝ) (z : ℍ) :
    cayley (rotation θ • z) = poincarePolarDirection (2 * θ) * cayley z := by
  let c : ℂ := Real.cos θ
  let s : ℂ := Real.sin θ
  let a := c + Complex.I * s
  let b := c - Complex.I * s
  let Z := (z : ℂ)
  let N := c * Z + s
  let D := -s * Z + c
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (rotation θ)
  have hG : 0 < G.det.val := by dsimp [G]; simp
  have hDen : UpperHalfPlane.denom G (z : ℂ) = D := by
    change ((-Real.sin θ : ℝ) : ℂ) * Z + c = D
    simp only [Complex.ofReal_neg, s, D]
  have hAct : ((rotation θ • z : ℍ) : ℂ) = N / D := by
    change ((G • z : ℍ) : ℂ) = _
    rw [UpperHalfPlane.coe_smul_of_det_pos hG, hDen]
    rfl
  have hD : D ≠ 0 := hDen ▸ UpperHalfPlane.denom_ne_zero G z
  have hZD := cayley_denominator_ne_zero (rotation θ • z)
  rw [hAct] at hZD
  have hZ : Z + Complex.I ≠ 0 := cayley_denominator_ne_zero z
  have hPlus : N + Complex.I * D = b * (Z + Complex.I) := by
    dsimp [N, D, b]
    ring_nf
    rw [show Complex.I ^ 2 = -1 by simp [pow_two, Complex.I_mul_I]]
    ring
  have hMinus : N - Complex.I * D = a * (Z - Complex.I) := by
    dsimp [N, D, a]
    ring_nf
    rw [show Complex.I ^ 2 = -1 by simp [pow_two, Complex.I_mul_I]]
    ring
  have hAB : a * b = 1 := by
    apply Complex.ext
    · simp only [a, b, c, s, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero,
        zero_sub]
      nlinarith only [Real.cos_sq_add_sin_sq θ]
    · simp only [a, b, c, s, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_im, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero,
        zero_sub]
      ring
  have hb : b ≠ 0 := by
    intro h
    simp [h] at hAB
  have hExp : poincarePolarDirection θ = a := by
    rw [poincarePolarDirection, Complex.exp_ofReal_mul_I]
    dsimp [a, c, s]
    ring
  have hDouble : poincarePolarDirection (2 * θ) = a * a := by
    rw [← hExp, poincarePolarDirection, poincarePolarDirection,
      show ((2 * θ : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by push_cast; ring, Complex.exp_add]
  have hRatio : a / b = a * a := by
    apply (div_eq_iff hb).2
    rw [mul_assoc, hAB, mul_one]
  unfold cayley
  rw [hAct]
  calc
    _ = (N - Complex.I * D) / (N + Complex.I * D) := by
      field_simp [hD, hZD, hPlus, hb, hZ] <;> ring
    _ = a / b * ((Z - Complex.I) / (Z + Complex.I)) := by
      rw [hPlus, hMinus, div_mul_div_comm]
    _ = _ := by rw [hRatio, hDouble]

/-- In the actual frame formulas, t is hyperbolic radius and twice θ
is the Euclidean polar angle in the centred unit disk. -/
theorem cayley_actual_rotation_axis (θ t : ℝ) :
    cayley (rotation θ • axis t) = poincarePolarRadius t • poincarePolarDirection (2 * θ) := by
  rw [cayley_actual_rotation, cayley_axis_polarRadius, RCLike.real_smul_eq_coe_mul, mul_comm] <;> rfl

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped UpperHalfPlane ENNReal MatrixGroups
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.Representation

namespace WP.V5.AmbientSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem integral_complex_ball_eq_polar {G : ℂ → E} {R : ℝ} (hR : 0 ≤ R)
    (hG : ContinuousOn G (closedBall 0 R)) :
    (∫ w in ball (0 : ℂ) R, G w) =
      ∫ r in (0 : ℝ)..R, ∫ α in (-Real.pi)..Real.pi, r • G (Complex.polarCoord.symm (r, α)) := by
  have hNull : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ sphere (0 : ℂ) R := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using Measure.addHaar_sphere (volume : Measure ℂ) (0 : ℂ) R
  have hSets : ball (0 : ℂ) R =ᵐ[(volume : Measure ℂ)] closedBall 0 R := by
    filter_upwards [hNull] with w hw
    change (dist w (0 : ℂ) < R) = (dist w (0 : ℂ) ≤ R)
    exact propext (lt_iff_le_and_ne.trans (and_iff_left (show dist w (0 : ℂ) ≠ R from hw)))
  rw [setIntegral_congr_set hSets, DiskPolarIntegral.integral_closedBall_zero_eq_polar_rectangle,
    Measure.volume_eq_prod]
  have hp : MapsTo Complex.polarCoord.symm (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) (closedBall 0 R) := by
    intro p hp
    simpa only [mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1]
      using hp.1.2
  have hProd : IntegrableOn (fun p : ℝ × ℝ => p.1 • G (Complex.polarCoord.symm p))
      (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) ((volume : Measure ℝ).prod volume) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 • G (Complex.polarCoord.symm p))
        (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := continuous_fst.continuousOn.smul
          (hG.comp DiskPolarIntegral.continuous_polarCoord_symm.continuousOn hp)
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_prod _ hProd]
  simp_rw [intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le), integral_Ioc_eq_integral_Ioo]

private theorem poincarePolarRadius_eq_tanh (t : ℝ) : poincarePolarRadius t = Real.tanh (t / 2) := by
  rw [Real.tanh_eq, poincarePolarRadius]
  have h : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add, add_halves]
  rw [Real.exp_neg]
  have hPos := Real.exp_pos (t / 2)
  calc
    _ = (Real.exp (t / 2) * Real.exp (t / 2) - 1) /
        (Real.exp (t / 2) * Real.exp (t / 2) + 1) := by rw [h]
    _ = _ := by
      field_simp [hPos.ne', show Real.exp (t / 2) + (Real.exp (t / 2))⁻¹ ≠ 0 by positivity,
        show Real.exp (t / 2) * Real.exp (t / 2) + 1 ≠ 0 by positivity] <;> ring

private theorem poincarePolarRadius_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ poincarePolarRadius t := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]
    simp [poincarePolarRadius]
  · exact (poincarePolarRadius_pos h).le

private theorem poincarePolarScale_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ poincarePolarScale t := by
  unfold poincarePolarScale
  have h0 := poincarePolarRadius_nonneg ht
  have h1 := poincarePolarRadius_lt_one t
  exact div_nonneg (sub_nonneg.mpr (by nlinarith only [h0, h1, mul_nonneg h0 (sub_nonneg.mpr h1.le)]))
    (by norm_num)

private theorem poincarePolar_jacobian {t : ℝ} (ht : 0 ≤ t) :
    poincarePolarScale t * (poincarePolarRadius t * (4 / (1 - poincarePolarRadius t ^ 2) ^ 2)) =
      Real.sinh t := by
  let r := poincarePolarRadius t
  have hr0 : 0 ≤ r := poincarePolarRadius_nonneg ht
  have h1 : r < 1 := poincarePolarRadius_lt_one t
  have hDen : 0 < 1 - r ^ 2 := by nlinarith only [hr0, h1, mul_nonneg hr0 (sub_nonneg.mpr h1.le)]
  calc
    _ = r / poincarePolarScale t := by
      change ((1 - r ^ 2) / 2) * (r * (4 / (1 - r ^ 2) ^ 2)) = r / ((1 - r ^ 2) / 2)
      field_simp [hDen.ne'] <;> ring
    _ = Real.sinh t := (div_eq_iff (show poincarePolarScale t ≠ 0 from
      ne_of_gt (by unfold poincarePolarScale; exact half_pos hDen))).mpr
      (sinh_mul_poincarePolarScale t).symm

private theorem polarCoord_actual_rotation_axis (t θ : ℝ) :
    Complex.polarCoord.symm (poincarePolarRadius t, 2 * θ) = cayley (rotation θ • axis t) := by
  rw [Complex.polarCoord_symm_apply, cayley_actual_rotation_axis, RCLike.real_smul_eq_coe_mul]
  congr 1
  simp only [poincarePolarDirection, Complex.exp_ofReal_mul_I]

private theorem integral_polar_angle_eq_frame (F : ℍ → E) (t : ℝ) :
    (∫ α in (-Real.pi)..Real.pi,
      F (UpperHalfPlane.ofComplex (inverseCayley (Complex.polarCoord.symm (poincarePolarRadius t, α))))) =
      (2 * Real.pi) • ∫ θ, F (rotation θ • axis t) ∂rotationAngleLaw := by
  let B (α : ℝ) :=
    F (UpperHalfPlane.ofComplex (inverseCayley (Complex.polarCoord.symm (poincarePolarRadius t, α))))
  have hPeriodic : Function.Periodic B (2 * Real.pi) := by
    intro α
    simp only [B, Complex.polarCoord_symm_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hFrame (θ : ℝ) : B (2 * θ) = F (rotation θ • axis t) := by
    let z : ℍ := rotation θ • axis t
    change F (UpperHalfPlane.ofComplex (inverseCayley
      (Complex.polarCoord.symm (poincarePolarRadius t, 2 * θ)))) = F z
    rw [polarCoord_actual_rotation_axis, show inverseCayley (cayley z) = (z : ℂ) from
      congrArg UpperHalfPlane.coe (cayleyHomeomorph.symm_apply_apply z), UpperHalfPlane.ofComplex_apply]
  change (∫ α in (-Real.pi)..Real.pi, B α) = _
  calc
    _ = ∫ α in (0 : ℝ)..(2 * Real.pi), B α := by
      simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
        hPeriodic.intervalIntegral_add_eq (-Real.pi) 0
    _ = (2 : ℝ) • ∫ θ in (0 : ℝ)..Real.pi, B (2 * θ) := by
      simpa only [mul_zero] using
        (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := Real.pi) B (2 : ℝ)).symm
    _ = _ := by
      simp_rw [hFrame, rotationAngleLaw, integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal Real.pi_pos.le, integral_Ico_eq_integral_Ioc,
        intervalIntegral.integral_of_le Real.pi_pos.le, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', mul_one]

/-- The Poincare area on the actual hyperbolic ball is the normalized
frame-angle integral with radial density `2 * π * sinh t`. -/
theorem integral_ball_I_eq_frame_polar {F : ℍ → E} (hF : Continuous F) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z in ball UpperHalfPlane.I T, F z) =
      ∫ t in (0 : ℝ)..T, (2 * Real.pi * Real.sinh t) •
        ∫ θ, F (rotation θ • axis t) ∂rotationAngleLaw := by
  let R := poincarePolarRadius T
  let G (w : ℂ) := (4 / (1 - ‖w‖ ^ 2) ^ 2) • F (UpperHalfPlane.ofComplex (inverseCayley w))
  have hR : 0 ≤ R := poincarePolarRadius_nonneg hT
  have hDisk (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) : ‖w‖ < 1 :=
    (show ‖w‖ ≤ R by simpa only [mem_closedBall, dist_zero_right] using hw).trans_lt
      (poincarePolarRadius_lt_one T)
  have hInv : ContinuousOn inverseCayley (closedBall (0 : ℂ) R) := by
    unfold inverseCayley
    exact ((continuous_const.mul (continuous_const.add continuous_id)).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn (fun w hw =>
        one_sub_ne_zero_of_norm_lt_one w (hDisk w hw)))
  have hImage : MapsTo inverseCayley (closedBall (0 : ℂ) R) UpperHalfPlane.ofComplex.source := by
    intro w hw
    rw [UpperHalfPlane.ofComplex, OpenPartialHomeomorph.symm_source,
      UpperHalfPlane.isOpenEmbedding_coe.toOpenPartialHomeomorph_target]
    exact ⟨⟨inverseCayley w, inverseCayley_im_pos w (hDisk w hw)⟩, rfl⟩
  have hWeight : ContinuousOn (fun w : ℂ => 4 / (1 - ‖w‖ ^ 2) ^ 2) (closedBall (0 : ℂ) R) :=
    continuousOn_const.div ((continuous_const.sub (continuous_norm.pow 2)).pow 2).continuousOn
      (fun w hw => pow_ne_zero _ (ne_of_gt (by
        nlinarith only [hDisk w hw, norm_nonneg w,
          mul_nonneg (norm_nonneg w) (sub_nonneg.mpr (hDisk w hw).le)])))
  have hG : ContinuousOn G (closedBall (0 : ℂ) R) := hWeight.smul
    (hF.comp_continuousOn (UpperHalfPlane.ofComplex.continuousOn.comp hInv hImage))
  rw [integral_ball_I_eq_cayley_disk, ← poincarePolarRadius_eq_tanh, integral_complex_ball_eq_polar hR hG]
  let g (r : ℝ) : E := ∫ α in (-Real.pi)..Real.pi, r • G (Complex.polarCoord.symm (r, α))
  have hSubst : (∫ t in (0 : ℝ)..T, poincarePolarScale t • g (poincarePolarRadius t)) =
      ∫ r in (0 : ℝ)..R, g r := by
    have hρcont : Continuous poincarePolarRadius :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_poincarePolarRadius t).continuousAt
    have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
      (a := 0) (b := T) hρcont.continuousOn (fun t _ => hasDerivAt_poincarePolarRadius t)
      (fun t ht => poincarePolarScale_nonneg (by simpa only [min_eq_left hT] using ht.1.le))
    have hZero : poincarePolarRadius 0 = 0 := by simp [poincarePolarRadius]
    simpa only [hZero, Function.comp_apply] using h
  change (∫ r in (0 : ℝ)..R, g r) = _
  rw [← hSubst]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  unfold g
  simp_rw [← intervalIntegral.integral_smul, G, Complex.norm_polarCoord_symm,
    abs_of_nonneg (poincarePolarRadius_nonneg ht.1), smul_smul, mul_assoc, poincarePolar_jacobian ht.1,
    intervalIntegral.integral_smul, integral_polar_angle_eq_frame, smul_smul, mul_comm (Real.sinh t)]
  simp only [mul_assoc]

end WP.V5.AmbientSpectral


noncomputable section

open WP.V5.Spectral.DetectorProof

namespace WP.V5.AmbientSpectral

/-- The physical radial weight corresponding to the original inverse Abel
kernel and the original probability measure on frame angles. -/
def actualAbelRadialWeight (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * Real.pi * Real.sinh t) * radialKernel f t

end WP.V5.AmbientSpectral


/-! The Iwasawa area-times-angle formula on the actual PSL₂ group. Left
translation preserves hyperbolic area and shifts the angle in the circle
of period π. The proper root orbit map gives a compact set of finite,
positive mass. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.FrameHaar.Classical
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame (project project_neg)

private theorem rotation_add (a b : ℝ) :
    Representation.rotation (a + b) = Representation.rotation a * Representation.rotation b := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Representation.rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem rotation_periodic :
    Function.Periodic (fun a => project (Representation.rotation a)) Real.pi := by
  intro a
  have h : Representation.rotation (a + Real.pi) = -(Representation.rotation a) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_neg]
    fin_cases i <;> fin_cases j <;> simp [Representation.rotation, Real.cos_add, Real.sin_add]
  exact (congrArg project h).trans (project_neg _)

private theorem exists_rotation_of_smul_I (g : PSL2) (hg : g • UpperHalfPlane.I = UpperHalfPlane.I) :
    ∃ t : ℝ, project (Representation.rotation t) = g := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hfix : Matrix.SpecialLinearGroup.mapGL ℝ A • UpperHalfPlane.I = UpperHalfPlane.I := hg
  obtain ⟨hd, ho⟩ := (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos (by simp)).mp hfix
  change A 0 0 = A 1 1 at hd
  change A 0 1 = -A 1 0 at ho
  have ho' : A 1 0 = -(A 0 1) := by linarith
  let w : ℂ := ⟨A 0 0, A 0 1⟩
  have hsq : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change A 0 0 * A 0 0 + A 0 1 * A 0 1 = 1
    have hdet := A.property
    rw [Matrix.det_fin_two, ← hd, ho'] at hdet
    nlinarith
  have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hc : Real.cos w.arg = A 0 0 := by simpa only [hw, one_mul] using Complex.norm_mul_cos_arg w
  have hs : Real.sin w.arg = A 0 1 := by simpa only [hw, one_mul] using Complex.norm_mul_sin_arg w
  refine ⟨w.arg, congrArg project ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Representation.rotation, hc, hs, hd, ho']

theorem left_mul_modelFrame (g : PSL2) (z : ℍ) :
    ∃ a : ℝ, ∀ t : ℝ, g * modelFrame (z, t) = modelFrame (g • z, a + t) := by
  let sectionFrame (x : ℍ) : PSL2 := project (UpperHalfPlane.toSL2R x)
  have hsection (x : ℍ) : sectionFrame x • UpperHalfPlane.I = x := UpperHalfPlane.toSL2R_smul_I x
  let k := (sectionFrame (g • z))⁻¹ * g * sectionFrame z
  have hk : k • UpperHalfPlane.I = UpperHalfPlane.I := by
    change (((sectionFrame (g • z))⁻¹ * g) * sectionFrame z) • UpperHalfPlane.I = _
    simp only [mul_smul, hsection]
    simpa only [hsection] using inv_smul_smul (sectionFrame (g • z)) UpperHalfPlane.I
  obtain ⟨a, ha⟩ := exists_rotation_of_smul_I k hk
  refine ⟨a, fun t => ?_⟩
  change g * (sectionFrame z * project (Representation.rotation t)) =
    sectionFrame (g • z) * project (Representation.rotation (a + t))
  rw [rotation_add, map_mul, ha]
  dsimp [k]
  group

end WP.V5.Local.FrameHaar.Classical


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameHaar.Classical
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

private theorem integral_rotationAngle_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Function.Periodic f Real.pi) (a : ℝ) :
    (∫ θ, f (a + θ) ∂rotationAngleLaw) = ∫ θ, f θ ∂rotationAngleLaw := by
  simp only [rotationAngleLaw, integral_smul_measure, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  congr 1
  simp only [add_comm a, intervalIntegral.integral_comp_add_right, zero_add]
  simpa only [add_comm Real.pi a, zero_add] using hf.intervalIntegral_add_eq a 0

private def rawAngularMeanCover (Γ : SurfaceGroup) (u : OrbitSurface Γ → ℂ) (t : ℝ) (z : ℍ) : ℂ :=
  ∫ θ, u (projection Γ (modelFrame (z, θ) • axis t)) ∂rotationAngleLaw

private theorem rawAngularMeanCover_invariant (Γ : SurfaceGroup) (u : OrbitSurface Γ → ℂ)
    (t : ℝ) (a : Deck Γ) (z : ℍ) :
    rawAngularMeanCover Γ u t ((a : PSL2) • z) = rawAngularMeanCover Γ u t z := by
  let F (θ : ℝ) := u (projection Γ (modelFrame (((a : PSL2) • z), θ) • axis t))
  have hF : Function.Periodic F Real.pi := by
    intro θ
    have hFrame : modelFrame (((a : PSL2) • z), θ + Real.pi) =
        modelFrame (((a : PSL2) • z), θ) := by
      unfold modelFrame
      exact congrArg (fun r : PSL2 => (QuotientGroup.mk
        (UpperHalfPlane.toSL2R ((a : PSL2) • z)) : PSL2) * r) (rotation_periodic θ)
    simp only [F, hFrame]
  obtain ⟨s, hs⟩ := left_mul_modelFrame (a : PSL2) z
  calc
    _ = ∫ θ, F (s + θ) ∂rotationAngleLaw := (integral_rotationAngle_shift hF s).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun θ => by
        dsimp only [F]
        rw [← hs θ, mul_smul]
        change u (projection Γ (a • (modelFrame (z, θ) • axis t))) = _
        rw [projection_smul Γ a]

/-- The original angular average is a well-defined literal point function
on the same quotient; the coordinate change shifts the original angle law. -/
def rawAngularMean (Γ : SurfaceGroup) (u : OrbitSurface Γ → ℂ) (t : ℝ) : OrbitSurface Γ → ℂ :=
  Quotient.lift (rawAngularMeanCover Γ u t) (by
    intro z w hzw
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hzw
    rw [← ha]
    exact rawAngularMeanCover_invariant Γ u t a w)

@[simp] theorem rawAngularMean_projection (Γ : SurfaceGroup) (u : OrbitSurface Γ → ℂ)
    (t : ℝ) (z : ℍ) : rawAngularMean Γ u t (projection Γ z) =
      ∫ θ, u (projection Γ (modelFrame (z, θ) • axis t)) ∂rotationAngleLaw := rfl

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local notation "Q" => ActualPDE.Surface l.group
local notation "μ" => ActualPDE.surfaceArea l.group
local notation "pSL" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

private theorem hasCompactSupport_comp_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) (u : A → ℂ)
    (hu : HasCompactSupport u) : HasCompactSupport (u ∘ h.symm) := by
  have hSupport : Function.support (u ∘ h.symm) = h '' Function.support u := by
    ext y
    constructor
    · intro hy
      exact ⟨h.symm y, hy, h.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [Function.mem_support, Function.comp_apply, h.symm_apply_apply] using hx
  rw [HasCompactSupport, tsupport, hSupport, ← h.image_closure]
  exact hu.image h.continuous

/-- The original literal angular mean on the same SL quotient that carries
the original closed differential Laplacian. -/
def originalNativeAngularMean (t : ℝ) (u : Q → ℂ) : Q → ℂ :=
  let e := liftHomeomorph Γ l
  rawAngularMean Γ (u ∘ e.symm) t ∘ e

@[simp] theorem originalNativeAngularMean_projection (t : ℝ) (u : Q → ℂ) (z : ℍ) :
    originalNativeAngularMean Γ l t u (pSL z) =
      ∫ θ, u (pSL (modelFrame (z, θ) • axis t)) ∂rotationAngleLaw := by
  let e := liftHomeomorph Γ l
  have hProj (w : ℍ) : e (pSL w) = projection Γ w := liftForward_projection Γ l w
  change rawAngularMean Γ (u ∘ e.symm) t (e (pSL z)) = _
  rw [hProj, rawAngularMean_projection]
  simp only [Function.comp_apply, ← hProj, e.symm_apply_apply]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "pSL" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

/-- The averaging formula has joint time and point continuity for bounded
continuous source functions, also for the original Laplacian companion. -/
theorem originalNativeAngularMean_continuous_joint (u : Q → ℂ) (hu : Continuous u)
    (B : ℝ) (hB : ∀ x, ‖u x‖ ≤ B) :
    Continuous (fun p : ℝ × Q => originalNativeAngularMean Γ l p.1 u p.2) := by
  letI := rotationAngleLaw_isProbability
  let π (p : ℝ × ℍ) := (p.1, pSL p.2)
  have hπ : IsOpenQuotientMap π := (IsOpenQuotientMap.id (X := ℝ)).prodMap
    (WP.Geometry.HyperbolicModel.OrbitSurface.isOpenQuotientMap_projection l.group)
  apply hπ.continuous_comp_iff.mp
  let F (p : ℝ × ℍ) (θ : ℝ) := u (pSL (modelFrame (p.2, θ) • axis p.1))
  have hArg : Continuous (fun p : (ℝ × ℍ) × ℝ => (p.1.2, p.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hFlow : Continuous (fun p : (ℝ × ℍ) × ℝ => modelFrame (p.1.2, p.2) • axis p.1.1) :=
    (continuous_modelFrame.comp hArg).smul
      (isometry_axis.continuous.comp (continuous_fst.comp continuous_fst))
  have hF : Continuous (Function.uncurry F) := hu.comp
    ((WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group).comp hFlow)
  have hFormula : ((fun p : ℝ × Q => originalNativeAngularMean Γ l p.1 u p.2) ∘ π) =
      fun p : ℝ × ℍ => ∫ θ, F p θ ∂rotationAngleLaw := by
    funext p
    change originalNativeAngularMean Γ l p.1 u (pSL p.2) = _
    exact originalNativeAngularMean_projection Γ l p.1 u p.2
  rw [hFormula]
  refine continuous_of_dominated (bound := fun _ => B) (fun p => ?_)
    (fun p => ae_of_all _ fun θ => hB _) (integrable_const B) (ae_of_all _ fun θ => ?_)
  · have h : Continuous (fun θ => F p θ) := by
      change Continuous (Function.uncurry F ∘ fun θ => (p, θ))
      exact hF.comp (continuous_const.prodMk continuous_id)
    exact h.aestronglyMeasurable
  · change Continuous (Function.uncurry F ∘ fun p => (p, θ))
    exact hF.comp (continuous_id.prodMk continuous_const)

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

private abbrev PointL2 (Γ : SurfaceGroup) := Lp ℂ 2 (area Γ)
private abbrev FrameL2 (Γ : SurfaceGroup) := Lp ℂ 2 (frameMeasure Γ)

/-- Isometric lift from the actual physical quotient to its actual oriented
frame space, using the same physical area marginal. -/
def actualFrameLiftL2 (Γ : SurfaceGroup) : PointL2 Γ →ₗᵢ[ℂ] FrameL2 Γ :=
  Lp.compMeasurePreservingₗᵢ ℂ (frameBase Γ) (frameBase_measurePreserving Γ)

theorem actualFrameFlow_preserving (Γ : SurfaceGroup) (t : ℝ) :
    MeasurePreserving (nativeGeodesicFlow Γ t) (frameMeasure Γ) (frameMeasure Γ) :=
  actual_frameRight_measurePreserving Γ (QuotientGroup.mk (diagonal t) : PSL2)

def actualFrameFlowL2 (Γ : SurfaceGroup) (t : ℝ) : FrameL2 Γ →ₗᵢ[ℂ] FrameL2 Γ :=
  Lp.compMeasurePreservingₗᵢ ℂ (nativeGeodesicFlow Γ t) (actualFrameFlow_preserving Γ t)

/-- The actual spherical averaging operator. Lift a point function to
frames, apply the physical geodesic flow, and take the adjoint lift. -/
def actualSphericalAverage (Γ : SurfaceGroup) (t : ℝ) : PointL2 Γ →L[ℂ] PointL2 Γ :=
  let J := (actualFrameLiftL2 Γ).toContinuousLinearMap
  let U := (actualFrameFlowL2 Γ t).toContinuousLinearMap
  J.adjoint.comp (U.comp J)

@[simp] theorem actualSphericalAverage_zero (Γ : SurfaceGroup) :
    actualSphericalAverage Γ 0 = ContinuousLinearMap.id ℂ (PointL2 Γ) := by
  have hId : (actualFrameFlowL2 Γ 0).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (FrameL2 Γ) := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    have h := Lp.coeFn_compMeasurePreserving f (actualFrameFlow_preserving Γ 0)
    filter_upwards [h] with x hx
    change Lp.compMeasurePreserving (nativeGeodesicFlow Γ 0)
      (actualFrameFlow_preserving Γ 0) f x = f x
    exact hx.trans (congrArg f (native_geodesicFlow_zero Γ x))
  change (actualFrameLiftL2 Γ).toContinuousLinearMap.adjoint.comp
    ((actualFrameFlowL2 Γ 0).toContinuousLinearMap.comp
      (actualFrameLiftL2 Γ).toContinuousLinearMap) = _
  rw [hId, ContinuousLinearMap.id_comp]
  simpa only [ContinuousLinearMap.one_def] using (actualFrameLiftL2 Γ).adjoint_comp_self

theorem norm_actualSphericalAverage_apply_le (Γ : SurfaceGroup) (t : ℝ) (f : PointL2 Γ) :
    ‖actualSphericalAverage Γ t f‖ ≤ ‖f‖ := by
  let J := (actualFrameLiftL2 Γ).toContinuousLinearMap
  let U := (actualFrameFlowL2 Γ t).toContinuousLinearMap
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one (by
    intro x
    rw [one_mul]
    exact ((actualFrameLiftL2 Γ).norm_map x).le)
  have hA : ‖J.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hJ
  have hNorm : ‖U (J f)‖ = ‖f‖ :=
    ((actualFrameFlowL2 Γ t).norm_map (J f)).trans ((actualFrameLiftL2 Γ).norm_map f)
  change ‖J.adjoint (U (J f))‖ ≤ ‖f‖
  calc
    _ ≤ ‖J.adjoint‖ * ‖U (J f)‖ := J.adjoint.le_opNorm _
    _ ≤ 1 * ‖f‖ := by rw [hNorm]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ = _ := one_mul _


private theorem actualSphericalAverage_inner_ae (Γ : SurfaceGroup) (t : ℝ) (f g : PointL2 Γ) :
    let J := actualFrameLiftL2 Γ
    let U := actualFrameFlowL2 Γ t
    (fun q => inner ℂ (J f q) (U (J g) q)) =ᵐ[frameMeasure Γ]
      fun q => inner ℂ (f (frameBase Γ q)) (g (frameBase Γ (nativeGeodesicFlow Γ t q))) := by
  intro J U
  have hf : ⇑(J f) =ᵐ[frameMeasure Γ] f ∘ frameBase Γ :=
    Lp.coeFn_compMeasurePreserving f (frameBase_measurePreserving Γ)
  have hg : ⇑(J g) =ᵐ[frameMeasure Γ] g ∘ frameBase Γ :=
    Lp.coeFn_compMeasurePreserving g (frameBase_measurePreserving Γ)
  have hFlow : ⇑(U (J g)) =ᵐ[frameMeasure Γ] (J g) ∘ nativeGeodesicFlow Γ t :=
    Lp.coeFn_compMeasurePreserving (J g) (actualFrameFlow_preserving Γ t)
  have hG := (actualFrameFlow_preserving Γ t).quasiMeasurePreserving.ae hg
  filter_upwards [hf, hFlow, hG] with q h₁ h₂ h₃
  change (J g) (nativeGeodesicFlow Γ t q) =
    g (frameBase Γ (nativeGeodesicFlow Γ t q)) at h₃
  rw [h₁, h₂]
  change inner ℂ (f (frameBase Γ q)) ((J g) (nativeGeodesicFlow Γ t q)) = _
  rw [h₃]

/-- The original matrix coefficient integrates the two point evaluations
before and after the physical flow over the original frame measure. -/
theorem actualSphericalAverage_inner (Γ : SurfaceGroup) (t : ℝ) (f g : PointL2 Γ) :
    inner ℂ f (actualSphericalAverage Γ t g) =
      ∫ q, inner ℂ (f (frameBase Γ q))
        (g (frameBase Γ (nativeGeodesicFlow Γ t q))) ∂frameMeasure Γ := by
  let J := (actualFrameLiftL2 Γ).toContinuousLinearMap
  let U := (actualFrameFlowL2 Γ t).toContinuousLinearMap
  change inner ℂ f (J.adjoint (U (J g))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae (actualSphericalAverage_inner_ae Γ t f g)

/-- In the original Iwasawa frame coordinates, the matrix coefficient
is the angular average around the same lifted point. The angular law
and the Dirichlet integration domain are the original ones. -/
theorem actualSphericalAverage_inner_coordinates (Γ : SurfaceGroup) (t : ℝ) (f g : PointL2 Γ) :
    inner ℂ f (actualSphericalAverage Γ t g) =
      ∫ z in dirichletDomain Γ, ∫ θ,
        inner ℂ (f (projection Γ z)) (g (projection Γ (modelFrame (z, θ) • axis t)))
          ∂rotationAngleLaw := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  let J := actualFrameLiftL2 Γ
  let U := actualFrameFlowL2 Γ t
  let F (q : FrameBundle Γ) := inner ℂ (f (frameBase Γ q))
    (g (frameBase Γ (nativeGeodesicFlow Γ t q)))
  let coord := frameProjection Γ ∘ modelFrame
  have hF : Integrable F (frameMeasure Γ) :=
    (L2.integrable_inner (J f) (U (J g))).congr (actualSphericalAverage_inner_ae Γ t f g)
  have hcoord : AEMeasurable coord (frameCoordinateMeasure Γ) :=
    ((continuous_frameProjection Γ).comp continuous_modelFrame).measurable.aemeasurable
  have hMap : Integrable F ((frameCoordinateMeasure Γ).map coord) := hF
  have hCoord : Integrable (F ∘ coord) (frameCoordinateMeasure Γ) := hMap.comp_aemeasurable hcoord
  calc
    _ = ∫ q, F q ∂frameMeasure Γ := actualSphericalAverage_inner Γ t f g
    _ = ∫ z in dirichletDomain Γ, ∫ θ, F (coord (z, θ)) ∂rotationAngleLaw := by
      change ∫ q, F q ∂(Measure.map coord (frameCoordinateMeasure Γ)) = _
      rw [integral_map hcoord hMap.aestronglyMeasurable]
      exact integral_prod (F ∘ coord) hCoord
    _ = _ := by
      apply setIntegral_congr_fun (measurable_dirichletDomain Γ)
      intro z _
      apply integral_congr_ae
      exact ae_of_all _ fun θ => by
        change inner ℂ (f (frameBase Γ (frameProjection Γ (modelFrame (z, θ)))))
          (g (frameBase Γ (nativeGeodesicFlow Γ t (frameProjection Γ (modelFrame (z, θ)))))) = _
        rw [frameBase_modelFrame, native_geodesicFlow_base]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups InnerProductSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.ConformalWitness
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup)

private theorem sphericalAverage_inner_raw_frame (t : ℝ) (f : Lp ℂ 2 (area Γ))
    (u : OrbitSurface Γ → ℂ) (hu : MemLp u 2 (area Γ)) :
    let F (q : FrameBundle Γ) := inner ℂ (f (frameBase Γ q))
      (u (frameBase Γ (nativeGeodesicFlow Γ t q)))
    Integrable F (frameMeasure Γ) ∧
      inner ℂ f (actualSphericalAverage Γ t (hu.toLp u)) = ∫ q, F q ∂frameMeasure Γ := by
  intro F
  let w := hu.toLp u
  let J := actualFrameLiftL2 Γ
  let U := actualFrameFlowL2 Γ t
  have hf : ⇑(J f) =ᵐ[frameMeasure Γ] f ∘ frameBase Γ :=
    Lp.coeFn_compMeasurePreserving f (frameBase_measurePreserving Γ)
  have hw : ⇑(J w) =ᵐ[frameMeasure Γ] u ∘ frameBase Γ :=
    (Lp.coeFn_compMeasurePreserving w (frameBase_measurePreserving Γ)).trans
      ((frameBase_measurePreserving Γ).quasiMeasurePreserving.ae hu.coeFn_toLp)
  have hg : ⇑(U (J w)) =ᵐ[frameMeasure Γ] (J w) ∘ nativeGeodesicFlow Γ t :=
    Lp.coeFn_compMeasurePreserving (J w) (actualFrameFlow_preserving Γ t)
  have hShift := (actualFrameFlow_preserving Γ t).quasiMeasurePreserving.ae hw
  have hFun : (fun q => inner ℂ (J f q) (U (J w) q)) =ᵐ[frameMeasure Γ] F := by
    filter_upwards [hf, hg, hShift] with q h₁ h₂ h₃
    exact congrArg₂ (inner ℂ) h₁ (h₂.trans h₃)
  refine ⟨(L2.integrable_inner (J f) (U (J w))).congr hFun, ?_⟩
  change inner ℂ f ((J.toContinuousLinearMap).adjoint (U (J w))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae hFun

/-- The descended angular integral is a representative of the original
bounded Hilbert-space spherical average. Both use the same area and angle. -/
theorem actualSphericalAverage_toLp_rawAngularMean (t : ℝ)
    (u : OrbitSurface Γ → ℂ) (hCont : Continuous u) (M : ℝ) (hBound : ∀ p, ‖u p‖ ≤ M)
    (hu : MemLp u 2 (area Γ)) (hA : MemLp (rawAngularMean Γ u t) 2 (area Γ)) :
    actualSphericalAverage Γ t (hu.toLp u) = hA.toLp (rawAngularMean Γ u t) := by
  letI := rotationAngleLaw_isProbability
  apply ext_inner_left ℂ
  intro f
  let F (q : FrameBundle Γ) := inner ℂ (f (frameBase Γ q))
    (u (frameBase Γ (nativeGeodesicFlow Γ t q)))
  let coord := frameProjection Γ ∘ modelFrame
  let W (z : ℍ) (θ : ℝ) := u (projection Γ (modelFrame (z, θ) • axis t))
  obtain ⟨hF, hEq⟩ := sphericalAverage_inner_raw_frame Γ t f u hu
  have hCoord : AEMeasurable coord (frameCoordinateMeasure Γ) :=
    ((continuous_frameProjection Γ).comp continuous_modelFrame).measurable.aemeasurable
  have hMap : Integrable F ((frameCoordinateMeasure Γ).map coord) := hF
  have hIntegrable : Integrable (F ∘ coord) (frameCoordinateMeasure Γ) :=
    hMap.comp_aemeasurable hCoord
  have hLP : (fun p => inner ℂ (f p) (rawAngularMean Γ u t p)) =ᵐ[area Γ]
      (fun p => inner ℂ (f p) (hA.toLp (rawAngularMean Γ u t) p)) := by
    filter_upwards [hA.coeFn_toLp] with p hp
    exact congrArg (inner ℂ (f p)) hp.symm
  have hPointInt : Integrable (fun p => inner ℂ (f p) (rawAngularMean Γ u t p)) (area Γ) :=
    (L2.integrable_inner f (hA.toLp (rawAngularMean Γ u t))).congr hLP.symm
  calc
    _ = ∫ q, F q ∂frameMeasure Γ := hEq
    _ = ∫ z in dirichletDomain Γ, ∫ θ, F (coord (z, θ)) ∂rotationAngleLaw := by
      change ∫ q, F q ∂(Measure.map coord (frameCoordinateMeasure Γ)) = _
      rw [integral_map hCoord hMap.aestronglyMeasurable]
      exact integral_prod (F ∘ coord) hIntegrable
    _ = ∫ z in dirichletDomain Γ, inner ℂ (f (projection Γ z)) (rawAngularMean Γ u t (projection Γ z)) := by
      apply setIntegral_congr_fun (measurable_dirichletDomain Γ)
      intro z _
      have hW : Continuous (W z) := hCont.comp ((continuous_projection Γ).comp
        ((continuous_modelFrame.comp (continuous_const.prodMk continuous_id)).smul continuous_const))
      have hi : Integrable (W z) rotationAngleLaw := Integrable.of_bound
        hW.measurable.aestronglyMeasurable M (ae_of_all _ fun _ => hBound _)
      calc
        _ = ∫ θ, inner ℂ (f (projection Γ z)) (W z θ) ∂rotationAngleLaw := by
          apply integral_congr_ae
          exact ae_of_all _ fun θ => by
            change inner ℂ (f (frameBase Γ (frameProjection Γ (modelFrame (z, θ)))))
              (u (frameBase Γ (nativeGeodesicFlow Γ t (frameProjection Γ (modelFrame (z, θ)))))) = _
            rw [frameBase_modelFrame, native_geodesicFlow_base]
        _ = _ := by
          change (∫ θ, inner ℂ (f (projection Γ z)) (W z θ) ∂rotationAngleLaw) =
            inner ℂ (f (projection Γ z)) (rawAngularMean Γ u t (projection Γ z))
          rw [rawAngularMean_projection]
          exact (innerSL ℂ (f (projection Γ z))).integral_comp_comm hi
    _ = ∫ p, inner ℂ (f p) (rawAngularMean Γ u t p) ∂area Γ := by
      change _ = ∫ p, inner ℂ (f p) (rawAngularMean Γ u t p)
        ∂(Measure.map (projection Γ) ((volume : Measure ℍ).restrict (dirichletDomain Γ)))
      rw [integral_map (measurable_projection Γ).aemeasurable hPointInt.aestronglyMeasurable]
    _ = _ := (integral_congr_ae hLP).trans (L2.inner_def _ _).symm

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Spectral.HuangContinuous WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local notation "Q" => ActualPDE.Surface l.group
local notation "μ" => ActualPDE.surfaceArea l.group
local notation "pSL" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- The native area is carried to the frame's point marginal by the already
proved exact coherent-lift identification on universal-cover points. -/
def nativeSphericalAreaL2Equiv : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (area Γ) :=
  measuredL2Equiv (liftHomeomorph Γ l).toMeasurableEquiv
    (liftForward_measurePreserving Γ l (quotientGeometrySpecification Γ))

/-- The physical spherical averaging operator is on the original closed
Laplacian's exact Hilbert space. -/
def originalNativeSphericalAverage (t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let U := nativeSphericalAreaL2Equiv Γ l
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((actualSphericalAverage Γ t).comp U.toContinuousLinearEquiv.toContinuousLinearMap)

theorem measuredL2Equiv_toLp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {m : Measure A} {n : Measure B} (e : A ≃ᵐ B) (he : MeasurePreserving e m n)
    (u : A → ℂ) (hu : MemLp u 2 m) :
    measuredL2Equiv e he (hu.toLp u) =
      (hu.comp_measurePreserving (he.symm e)).toLp (u ∘ e.symm) := by
  apply Lp.ext
  have hA := Lp.coeFn_compMeasurePreserving (hu.toLp u) (he.symm e)
  have hB := (he.symm e).quasiMeasurePreserving.ae hu.coeFn_toLp
  have hC := (hu.comp_measurePreserving (he.symm e)).coeFn_toLp
  filter_upwards [hA, hB, hC] with y hy hU hV
  exact hy.trans (hU.trans hV.symm)

theorem originalNativeSphericalAverage_toLp (t : ℝ) (u : Q → ℂ)
    (hCont : Continuous u) (M : ℝ) (hBound : ∀ p, ‖u p‖ ≤ M) (hu : MemLp u 2 μ)
    (hA : MemLp (originalNativeAngularMean Γ l t u) 2 μ) :
    originalNativeSphericalAverage Γ l t (hu.toLp u) = hA.toLp (originalNativeAngularMean Γ l t u) := by
  let e := (liftHomeomorph Γ l).toMeasurableEquiv
  let he : MeasurePreserving e μ (area Γ) :=
    liftForward_measurePreserving Γ l (quotientGeometrySpecification Γ)
  let U := measuredL2Equiv e he
  let v : OrbitSurface Γ → ℂ := u ∘ e.symm
  let hv := hu.comp_measurePreserving (he.symm e)
  let hW := hA.comp_measurePreserving (he.symm e)
  have hEq : originalNativeAngularMean Γ l t u ∘ e.symm = rawAngularMean Γ v t := by
    funext p
    change rawAngularMean Γ (u ∘ e.symm) t (e (e.symm p)) = _
    rw [e.apply_symm_apply]
  have hW' := hEq ▸ hW
  have hSame : U (hA.toLp (originalNativeAngularMean Γ l t u)) =
      hW'.toLp (rawAngularMean Γ v t) := by
    rw [measuredL2Equiv_toLp]
    apply Lp.ext
    filter_upwards [hW.coeFn_toLp, hW'.coeFn_toLp] with p hp hq
    exact hp.trans ((congrFun hEq p).trans hq.symm)
  apply U.injective
  change U (U.symm (actualSphericalAverage Γ t (U (hu.toLp u)))) = _
  rw [U.apply_symm_apply, hSame, measuredL2Equiv_toLp]
  refine actualSphericalAverage_toLp_rawAngularMean Γ t v
    (hCont.comp (liftHomeomorph Γ l).symm.continuous) M (fun p => hBound (e.symm p)) hv hW'

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixGroups Pointwise UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicDirichlet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.DetectorProof
open WP.V5.Task2.CriticalMoving

namespace WP.V5.AmbientSpectral

/-- The physical polar-area formula centered at a literal upstairs point,
with the same `modelFrame` used by the original quotient means. -/
theorem integral_plane_radial_eq_frame (f : ℝ → ℝ) (hRadius : ContinuousOn (radialKernel f) (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (hSupp : ∀ t ≥ T, radialKernel f t = 0)
    (g : ℍ → ℂ) (hg : Continuous g) (z : ℍ) :
    (∫ y : ℍ, (radialKernel f (dist z y) : ℂ) * g y) =
      ∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t •
        ∫ θ, g (modelFrame (z, θ) • axis t) ∂rotationAngleLaw := by
  let a := UpperHalfPlane.toSL2R z
  let F (y : ℍ) := (radialKernel f (dist z y) : ℂ) * g y
  let J (y : ℍ) := F (a • y)
  have ha : a • UpperHalfPlane.I = z := UpperHalfPlane.toSL2R_smul_I z
  have hDist (y : ℍ) : dist z (a • y) = dist UpperHalfPlane.I y := by
    rw [← ha]
    exact (isometry_smul ℍ a).dist_eq _ _
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp (hRadius.comp_continuous
      (continuous_const.dist continuous_id) (fun _ => dist_nonneg))).mul hg
  have hJ : Continuous J := hF.comp (continuous_const_smul a)
  have hMP : MeasurePreserving (fun y : ℍ => a • y) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ a) volume
  have hUpstairs : (∫ y : ℍ, F y) = ∫ y : ℍ, J y :=
    (hMP.integral_comp (measurableEmbedding_const_smul a) F).symm
  have hBall : (∫ y : ℍ, J y) = ∫ y in ball UpperHalfPlane.I T, J y := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    by_cases hy : y ∈ ball UpperHalfPlane.I T
    · rw [indicator_of_mem hy]
    · have hOutside : T ≤ dist UpperHalfPlane.I y := by
        simpa only [mem_ball, dist_comm y UpperHalfPlane.I, not_lt] using hy
      simp [J, F, indicator_of_notMem hy, hDist, hSupp _ hOutside]
  change (∫ y : ℍ, F y) = _
  rw [hUpstairs, hBall, integral_ball_I_eq_frame_polar hJ hT]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  have hAngle (θ : ℝ) : J (rotation θ • axis t) =
      (radialKernel f t : ℂ) * g (modelFrame (z, θ) • axis t) := by
    have hρ : dist UpperHalfPlane.I (rotation θ • axis t) = t := by
      have hA : axis 0 = UpperHalfPlane.I := by
        apply UpperHalfPlane.ext_re_im <;> simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
      calc
        _ = dist (rotation θ • axis 0) (rotation θ • axis t) := by rw [hA, rotation_smul_I]
        _ = dist (axis 0) (axis t) := (isometry_smul ℍ (rotation θ)).dist_eq _ _
        _ = dist (0 : ℝ) t := isometry_axis.dist_eq _ _
        _ = t := by rw [dist_comm, dist_zero_right, Real.norm_of_nonneg ht.1]
    simp only [J, F, hDist, hρ, modelFrame, mul_smul, mk_smul, a]
  simp only [hAngle, ← Complex.real_smul, integral_smul, smul_smul, actualAbelRadialWeight]

section Unfolding

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "Q" => ActualPDE.Surface Γ
local notation "qArea" => ActualPDE.surfaceArea Γ
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ

/-- Unfold the original continuous quotient kernel into its literal free
plane radial kernel. Absolute convergence comes from compact support of
the row upstairs, using the exact native Dirichlet tiling. -/
theorem integral_orbitAbelKernel_eq_plane (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0) (u : Q → ℂ) (hu : Continuous u) (z : ℍ) :
    (∫ q : Q, (orbitAbelKernel Γ f (π z) q : ℂ) * u q ∂qArea) =
      ∫ y : ℍ, (radialKernel f (dist z y) : ℂ) * u (π y) := by
  let F (y : ℍ) := (radialKernel f (dist z y) : ℂ) * u (π y)
  let W (q : Q) := (orbitAbelKernel Γ f (π z) q : ℂ) * u q
  let D := dirichletCell Γ UpperHalfPlane.I
  have hD := isFundamentalDomain_dirichletCell Γ UpperHalfPlane.I
  have hπ := WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection Γ
  have hKernel := radialKernel_continuousOn_physical f hSmooth hEven T hT hf
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp (hKernel.comp_continuous
      (continuous_const.dist continuous_id) (fun _ => dist_nonneg))).mul (hu.comp hπ)
  have hRow : Continuous (fun q : Q => orbitAbelKernel Γ f (π z) q) := by
    change Continuous ((fun p : Q × Q => orbitAbelKernel Γ f p.1 p.2) ∘ fun q : Q => (π z, q))
    exact (continuous_orbitAbelKernel Γ f hSmooth hEven T hT hf).comp
      (continuous_const.prodMk continuous_id)
  have hW : Continuous W := (Complex.continuous_ofReal.comp hRow).mul hu
  have hSupport : HasCompactSupport F := by
    have hSub : Function.support F ⊆ closedBall z T := by
      intro y hy
      by_contra hOutside
      have hDist : T ≤ dist z y := by
        have : T < dist y z := lt_of_not_ge (by simpa only [mem_closedBall] using hOutside)
        simpa only [dist_comm y z] using this.le
      exact hy (by simp [F, radialKernel_zero_outside f T hf hDist])
    exact (isCompact_closedBall z T).of_isClosed_subset (isClosed_tsupport F)
      (closure_minimal hSub isClosed_closedBall)
  have hInt : Integrable F := hF.integrable_of_hasCompactSupport hSupport
  have hMap : qArea = Measure.map π ((volume : Measure ℍ).restrict D) :=
    area_eq_map_restrict_dirichletCell Γ UpperHalfPlane.I
  have hPull : (∫ q : Q, W q ∂qArea) = ∫ y in D, W (π y) := by
    rw [hMap, integral_map hπ.measurable.aemeasurable hW.aestronglyMeasurable]
  have hTerms (a : Γ) : AEStronglyMeasurable (fun y : ℍ => F (a • y))
      ((volume : Measure ℍ).restrict D) := (hF.comp (continuous_const_smul a)).aestronglyMeasurable
  have hAbs : (∑' a : Γ, ∫⁻ y in D, ‖F (a • y)‖ₑ) ≠ (⊤ : ℝ≥0∞) := by
    rw [← hD.lintegral_eq_tsum'' (fun y => ‖F y‖ₑ)]
    exact hInt.2.ne
  have hPeriodicSum (y : ℍ) : W (π y) = ∑' a : Γ, F (a • y) := by
    have hProj (a : Γ) : π (a • y) = π y := by
      exact ((WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Γ y (a • y)).mpr
        ⟨a, rfl⟩).symm
    simp only [W, orbitAbelKernel_projection, periodizedAbelKernel, Complex.ofReal_tsum,
      F, hProj, tsum_mul_right] <;> rfl
  change (∫ q : Q, W q ∂qArea) = ∫ y : ℍ, F y
  rw [hPull]
  simp_rw [hPeriodicSum]
  rw [MeasureTheory.integral_tsum hTerms hAbs, ← hD.integral_eq_tsum'' F hInt]

end Unfolding

section Original

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

/-- The actual radial time integral of the original native angular mean
is pointwise the actual full periodized kernel row. -/
theorem originalNativeAngularMean_weighted_eq_orbitAbelKernel (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0) (u : Q → ℂ) (hu : Continuous u) (z : ℍ) :
    (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t • originalNativeAngularMean Γ l t u (π z)) =
      ∫ q : Q, (orbitAbelKernel l.group f (π z) q : ℂ) * u q ∂qArea := by
  rw [integral_orbitAbelKernel_eq_plane l.group f hSmooth hEven hT hf u hu z]
  change (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t • originalNativeAngularMean Γ l t u (π z)) =
    ∫ y : ℍ, (radialKernel f (dist z y) : ℂ) * (u ∘ π) y
  rw [integral_plane_radial_eq_frame f (radialKernel_continuousOn_physical f hSmooth hEven T hT hf)
    hT (fun _ ht => radialKernel_zero_outside f T hf ht) (u ∘ π)
    (hu.comp (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group)) z]
  simp only [originalNativeAngularMean_projection, Function.comp_apply]

end Original

end WP.V5.AmbientSpectral
