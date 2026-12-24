import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalAverage
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ConformalLaplacian
import Papers.WP.Proof.Geometry.CayleyAreaChange
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.MobiusLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.Prod


noncomputable section
set_option autoImplicit false

open Set Metric
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open WP.V5.Stage1.MarkedQuotientTransport
open scoped ContDiff

namespace WP.V5.AmbientSpectral

/-- Pull back the original positive upper-half-plane operator through the
actual inverse Cayley chart. The conformal coefficient is that of the
unit disk with the same Poincare metric. -/
theorem actual_disk_positive_laplacian (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im})
    {w : ℂ} (hw : ‖w‖ < 1) :
    -(((1 - ‖w‖ ^ 2) ^ 2 / 4 : ℝ) : ℂ) * Laplacian.laplacian (f ∘ inverseCayley) w =
      -((((inverseCayley w).im) ^ 2 : ℝ) : ℂ) * Laplacian.laplacian f (inverseCayley w) := by
  let U : Set ℂ := ball 0 1
  let V : Set ℂ := {z : ℂ | 0 < z.im}
  have hwU : w ∈ U := by simpa only [U, mem_ball, dist_zero_right] using hw
  have hOpenV : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
  have hA (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ inverseCayley z := by
    have hn := one_sub_ne_zero_of_norm_lt_one z (by simpa only [U, mem_ball, dist_zero_right] using hz)
    exact ((analyticAt_const (v := Complex.I)).mul
      ((analyticAt_const (v := (1 : ℂ))).add analyticAt_id)).div
      ((analyticAt_const (v := (1 : ℂ))).sub analyticAt_id) hn
  have hLocal : ContDiffAt ℝ 2 f (inverseCayley w) :=
    (hf _ (inverseCayley_im_pos w hw)).contDiffAt
      (hOpenV.mem_nhds (inverseCayley_im_pos w hw))
  have h := laplacian_comp_analytic f inverseCayley w hLocal (hA w hwU)
  have hn := one_sub_ne_zero_of_norm_lt_one w hw
  have hI : 0 < (inverseCayley w).im := inverseCayley_im_pos w hw
  have hTwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by
    change ‖((2 : ℝ) : ℂ)‖ = (2 : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hD : (inverseCayleyFDeriv w).det = ‖deriv inverseCayley w‖ ^ 2 := by
    rw [det_inverseCayleyFDeriv, (hasDerivAt_inverseCayley w hn).deriv,
      norm_div, norm_mul, hTwo, Complex.norm_I, mul_one, div_pow, norm_pow, ← pow_mul]
    norm_num
  have hArea := inverseCayley_density_jacobian w hw
  rw [hD, abs_of_nonneg (sq_nonneg _)] at hArea
  have hN : 0 < 1 - ‖w‖ ^ 2 := by nlinarith only [hw, norm_nonneg w]
  have hScale : ((1 - ‖w‖ ^ 2) ^ 2 / 4) * ‖deriv inverseCayley w‖ ^ 2 =
      (inverseCayley w).im ^ 2 := by
    field_simp [hN.ne', hI.ne'] at hArea ⊢
    linarith only [hArea]
  rw [h, Complex.normSq_eq_norm_sq, Complex.real_smul, ← mul_assoc, neg_mul,
    ← Complex.ofReal_mul, hScale]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups ContDiff
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.Representation WP.V5.Stage1.MarkedQuotientTransport

namespace WP.V5.AmbientSpectral

private theorem inverseCayley_cayley_coe (w : ℍ) : inverseCayley (cayley w) = (w : ℂ) :=
  congrArg (fun p : ℍ => (p : ℂ)) (cayleyHomeomorph.symm_apply_apply w)

/-- Pullback of the original upper-half-plane function to the disk centered
at the actual point of the original covering frame. -/
def centeredDiskFunction (f : ℂ → ℂ) (z : ℍ) : ℂ → ℂ :=
  f ∘ mobiusExpression z.toSL2R ∘ inverseCayley

private theorem isOpen_positiveImaginary : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private theorem mapsTo_mobius_positiveImaginary (g : SL(2, ℝ)) :
    MapsTo (mobiusExpression g) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := by
  intro w hw
  let z : ℍ := ⟨w, hw⟩
  change 0 < (mobiusExpression g (z : ℂ)).im
  rw [mobiusExpression_coe]
  exact (g • z).im_pos

private theorem contDiffOn_mobius_positiveImaginary {n : ℕ∞ω} (g : SL(2, ℝ)) :
    ContDiffOn ℝ n (mobiusExpression g) {z : ℂ | 0 < z.im} := by
  have hAffine (a b : ℂ) : ContDiffOn ℝ n (fun z : ℂ => a * z + b) {z : ℂ | 0 < z.im} :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  unfold mobiusExpression
  simp only [div_eq_mul_inv]
  refine (hAffine _ _).mul ((hAffine _ _).fun_inv (fun w hw => ?_))
  exact mobius_denominator_ne_zero g ⟨w, hw⟩

private theorem contDiffOn_inverseCayley_ball {n : ℕ∞ω} :
    ContDiffOn ℝ n inverseCayley (ball (0 : ℂ) 1) := by
  have hNum : ContDiff ℝ n (fun w : ℂ => Complex.I * (1 + w)) :=
    contDiff_const.mul (contDiff_const.add contDiff_id)
  have hDen : ContDiff ℝ n (fun w : ℂ => 1 - w) := contDiff_const.sub contDiff_id
  unfold inverseCayley
  simp only [div_eq_mul_inv]
  refine hNum.contDiffOn.mul (hDen.contDiffOn.fun_inv (fun w hw => ?_))
  exact one_sub_ne_zero_of_norm_lt_one w (by simpa only [mem_ball, dist_zero_right] using hw)

/-- The centered disk representation preserves the regularity of the exact
original lift of the differential core. -/
theorem contDiffOn_centeredDiskFunction {n : ℕ∞ω} (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ n f {z : ℂ | 0 < z.im}) (z : ℍ) :
    ContDiffOn ℝ n (centeredDiskFunction f z) (ball 0 1) :=
  (hf.comp (contDiffOn_mobius_positiveImaginary z.toSL2R)
    (mapsTo_mobius_positiveImaginary z.toSL2R)).comp contDiffOn_inverseCayley_ball
    (fun w hw => inverseCayley_im_pos w (by simpa only [mem_ball, dist_zero_right] using hw))

@[simp] theorem centeredDiskFunction_polar (f : ℂ → ℂ) (z : ℍ) (t θ : ℝ) :
    centeredDiskFunction f z (poincarePolarRadius t • poincarePolarDirection (2 * θ)) =
      f (↑(modelFrame (z, θ) • axis t : ℍ) : ℂ) := by
  rw [← cayley_actual_rotation_axis, centeredDiskFunction, Function.comp_apply,
    Function.comp_apply, inverseCayley_cayley_coe, mobiusExpression_coe, modelFrame, mul_smul,
    WP.V5.RootedHolonomy.psl_mk_smul, WP.V5.RootedHolonomy.psl_mk_smul]

/-- In the disk centered at the actual original covering point, the disk
positive Laplacian is the literal original positive upper-half-plane expression. -/
theorem positive_laplacian_centeredDisk_polar (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im}) (z : ℍ) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    let p := poincarePolarRadius t • poincarePolarDirection (2 * θ)
    let y := modelFrame (z, θ) • axis t
    (-(poincarePolarScale t ^ 2) : ℝ) • Laplacian.laplacian (centeredDiskFunction f z) p =
      -((y.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian f (y : ℂ) := by
  intro p y
  let w := rotation θ • axis t
  have hpW : p = cayley w := (cayley_actual_rotation_axis θ t).symm
  have hAbs : ‖p‖ = poincarePolarRadius t := by
    simp [p, norm_smul, Real.norm_eq_abs, abs_of_pos (poincarePolarRadius_pos ht),
      norm_poincarePolarDirection]
  have hp : ‖p‖ < 1 := by rw [hAbs]; exact poincarePolarRadius_lt_one t
  have hComp := hf.comp (contDiffOn_mobius_positiveImaginary z.toSL2R)
    (mapsTo_mobius_positiveImaginary z.toSL2R)
  have hDisk := actual_disk_positive_laplacian (f ∘ mobiusExpression z.toSL2R) hComp hp
  have hy : z.toSL2R • w = y := by
    simp only [w, y, modelFrame, mul_smul, WP.V5.RootedHolonomy.psl_mk_smul]
  have hUp := positive_hyperbolic_pullback f z.toSL2R w
    ((hf _ (z.toSL2R • w).im_pos).contDiffAt
      (isOpen_positiveImaginary.mem_nhds (z.toSL2R • w).im_pos))
  have hCoef : (poincarePolarScale t) ^ 2 = (1 - ‖p‖ ^ 2) ^ 2 / 4 := by
    rw [hAbs]
    unfold poincarePolarScale
    ring
  have hW : inverseCayley p = (w : ℂ) := by rw [hpW, inverseCayley_cayley_coe]
  have hCentered : centeredDiskFunction f z =
      (f ∘ mobiusExpression z.toSL2R) ∘ inverseCayley := rfl
  change (-(poincarePolarScale t ^ 2) : ℝ) • _ = _
  rw [hCoef, Complex.real_smul, Complex.ofReal_neg, hCentered, hDisk, hW, ← hy]
  exact hUp

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter
open scoped _root_.Topology

namespace WP.V5.AmbientSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Euclidean polar Laplacian identity multiplied by the squared
radius, with the actual first and second derivatives along the two curves. -/
theorem polar_euclidean_differential_identity (f : ℂ → E) (r θ : ℝ)
    (hf : ∀ᶠ z in 𝓝 (r • poincarePolarDirection θ), DifferentiableAt ℝ f z)
    (B : ℂ →L[ℝ] ℂ →L[ℝ] E)
    (hB : HasFDerivAt (fderiv ℝ f) B (r • poincarePolarDirection θ)) :
    let radial := fun u : ℝ => u • poincarePolarDirection θ
    let angular := fun u : ℝ => r • poincarePolarDirection u
    r ^ 2 • (B 1 1 + B Complex.I Complex.I) =
      r ^ 2 • deriv (deriv (f ∘ radial)) r + r • deriv (f ∘ radial) r +
        deriv (deriv (f ∘ angular)) θ := by
  intro radial angular
  let e := poincarePolarDirection θ
  let n := Complex.I * e
  let D := fderiv ℝ f (r • e)
  have hRadial (u : ℝ) : HasDerivAt radial e u := by
    change HasDerivAt (fun x : ℝ => x • e) e u
    simpa only [id_eq, one_smul] using (hasDerivAt_id u).smul_const e
  have hAngular (u : ℝ) :
      HasDerivAt angular (r • (Complex.I * poincarePolarDirection u)) u :=
    (hasDerivAt_poincarePolarDirection u).const_smul r
  have hAngular' : HasDerivAt (fun u : ℝ => r • (Complex.I * poincarePolarDirection u))
      (-(r • e)) θ := by
    have h := ((hasDerivAt_poincarePolarDirection θ).const_mul Complex.I).const_smul r
    change HasDerivAt (fun u : ℝ => r • (Complex.I * poincarePolarDirection u))
      (r • (Complex.I * (Complex.I * poincarePolarDirection θ))) θ at h
    simpa only [e, ← mul_assoc, Complex.I_mul_I, neg_one_mul, smul_neg] using h
  have hFD : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f (radial s) :=
    (hRadial r).continuousAt.tendsto.eventually hf
  have hFA : ∀ᶠ s in 𝓝 θ, DifferentiableAt ℝ f (angular s) :=
    (hAngular θ).continuousAt.tendsto.eventually hf
  have hDr : deriv (f ∘ radial) r = D e :=
    (hFD.self_of_nhds.hasFDerivAt.comp_hasDerivAt r (hRadial r)).deriv
  have hDrr : deriv (deriv (f ∘ radial)) r = B e e := by
    have h := hasDerivAt_deriv_comp_polar_curve
      (Eventually.of_forall hRadial) (hasDerivAt_const r e)
      hFD hB
    simpa only [map_zero, add_zero] using h.deriv
  have hDθθ : deriv (deriv (f ∘ angular)) θ =
      B (r • n) (r • n) + D (-(r • e)) := by
    exact (hasDerivAt_deriv_comp_polar_curve (Eventually.of_forall hAngular) hAngular'
      hFA hB).deriv
  have hTrace := polar_hessian_trace B e (norm_poincarePolarDirection θ)
  rw [← hTrace, hDrr, hDr, hDθθ]
  change r ^ 2 • (B e e + B n n) =
    r ^ 2 • B e e + r • D e + (B (r • n) (r • n) + D (-(r • e)))
  simp only [map_smul, ContinuousLinearMap.smul_apply, map_neg]
  module

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff Topology

namespace WP.V5.AmbientSpectral

/-- Darboux divergence on the unit disk, before averaging. The angular
derivative here is in the true circular angle, twice the frame angle. -/
theorem disk_darboux_pointwise (f : ℂ → ℂ) (hf : ContDiffOn ℝ 2 f (ball 0 1))
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    let r := poincarePolarRadius t
    let L := poincarePolarScale t
    let e := poincarePolarDirection θ
    let timed := fun s => f (poincarePolarRadius s • e)
    let angular := fun φ => f (r • poincarePolarDirection φ)
    Real.cosh t • deriv timed t + Real.sinh t • deriv (deriv timed) t =
      (Real.sinh t * L ^ 2) • Laplacian.laplacian f (r • e) -
        (Real.sinh t)⁻¹ • deriv (deriv angular) θ := by
  intro r L e timed angular
  let p := r • e
  let radial := fun q : ℝ => f (q • e)
  let s := Real.sinh t
  have hr : 0 < r := poincarePolarRadius_pos ht
  have hs : 0 < s := Real.sinh_pos_iff.mpr ht
  have hp : p ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right]
    change ‖r • e‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_poincarePolarDirection, mul_one]
    exact poincarePolarRadius_lt_one t
  have hFAt : ContDiffAt ℝ 2 f p := (hf p hp).contDiffAt (isOpen_ball.mem_nhds hp)
  have hDiff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z := by
    filter_upwards [isOpen_ball.mem_nhds hp] with z hz
    exact ((hf z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hRadLocal : ∀ᶠ q in 𝓝 r, DifferentiableAt ℝ radial q := by
    have hCont : Continuous (fun q : ℝ => q • e) := continuous_id.smul continuous_const
    filter_upwards [hCont.continuousAt.tendsto.eventually hDiff] with q hq
    exact hq.comp q ((differentiableAt_id.smul_const e))
  have hRad : ContDiffAt ℝ 2 radial r :=
    hFAt.comp r (contDiff_id.smul contDiff_const).contDiffAt
  have hRadTwo : HasDerivAt (deriv radial) (deriv (deriv radial) r) r :=
    ((hRad.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hTimedOne : deriv timed t = L • deriv radial r := by
    exact ((hRad.differentiableAt (by norm_num)).hasDerivAt.scomp t
      (hasDerivAt_poincarePolarRadius t)).deriv
  have hTimedTwo : deriv (deriv timed) t =
      (-(r : ℝ) * L) • deriv radial r + L ^ 2 • deriv (deriv radial) r :=
    (hasDerivAt_radial_deriv_comp hRadLocal hRadTwo).deriv
  have hB := ((hFAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let B := fderiv ℝ (fderiv ℝ f) p
  have hTrace : Laplacian.laplacian f p = B 1 1 + B Complex.I Complex.I := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [B, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
  have hPolar : r ^ 2 • Laplacian.laplacian f p =
      r ^ 2 • deriv (deriv radial) r + r • deriv radial r + deriv (deriv angular) θ := by
    rw [hTrace]
    exact polar_euclidean_differential_identity f r θ hDiff B hB
  have hSL : s * L = r := sinh_mul_poincarePolarScale t
  have hSecond : s * L ^ 2 = s⁻¹ * r ^ 2 := by
    rw [← hSL]
    field_simp [hs.ne']
  have hFirst : s⁻¹ * r = L := by
    rw [← hSL, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hCoeff : Real.cosh t * L + s * (-(r : ℝ) * L) = L := by
    calc
      _ = (Real.cosh t - r * s) * L := by ring
      _ = _ := by rw [cosh_sub_poincarePolarRadius_mul_sinh, one_mul]
  rw [hTimedOne, hTimedTwo]
  calc
    _ = (Real.cosh t * L + s * (-(r : ℝ) * L)) • deriv radial r +
        (s * L ^ 2) • deriv (deriv radial) r := by module
    _ = s⁻¹ • (r ^ 2 • deriv (deriv radial) r + r • deriv radial r) := by
      rw [hCoeff, hSecond, smul_add, smul_smul, smul_smul, hFirst, add_comm]
    _ = s⁻¹ • (r ^ 2 • Laplacian.laplacian f p) -
        s⁻¹ • deriv (deriv angular) θ := by
      rw [hPolar]
      module
    _ = _ := by rw [smul_smul, ← hSecond]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ContDiff

namespace WP.V5.AmbientSpectral

private theorem poincarePolarDirection_periodic :
    Function.Periodic poincarePolarDirection (2 * Real.pi) := by
  intro θ
  unfold poincarePolarDirection
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → E} {P : ℝ} (h : Function.Periodic a P) : Function.Periodic (deriv a) P := by
  intro θ
  rw [← deriv_comp_add_const]
  exact congrArg (fun f : ℝ → E => deriv f θ) (funext h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The true angular second derivative has a periodic primitive when
parameterized by the original half-angle on its original interval. -/
theorem frameAngular_second_has_periodic_primitive (f : ℂ → E) (r : ℝ)
    (hSmooth : ContDiff ℝ 2 (fun φ : ℝ => f (r • poincarePolarDirection φ))) :
    let a := fun φ : ℝ => f (r • poincarePolarDirection φ)
    let T := fun θ : ℝ => (1 / 2 : ℝ) • deriv a (2 * θ)
    let T₂ := fun θ : ℝ => deriv (deriv a) (2 * θ)
    (∀ θ, HasDerivAt T (T₂ θ) θ) ∧ Continuous T₂ ∧ T Real.pi = T 0 := by
  intro a T T₂
  have ha : Function.Periodic a (2 * Real.pi) :=
    fun θ => congrArg (fun w : ℂ => f (r • w)) (poincarePolarDirection_periodic θ)
  have ha₁ : ContDiff ℝ (1 + 1) a := by norm_num at *; exact hSmooth
  have ha' : ContDiff ℝ 1 (deriv a) := ha₁.deriv'
  have ha'' : ContDiff ℝ 0 (deriv (deriv a)) :=
    ContDiff.deriv' (n := 0) (by simpa only [zero_add] using ha')
  have hd (θ : ℝ) : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul (2 : ℝ)
  constructor
  · intro θ
    have h₁ : HasDerivAt (deriv a) (deriv (deriv a) (2 * θ)) (2 * θ) :=
      (ha'.differentiable one_ne_zero (2 * θ)).hasDerivAt
    have h₂ := (h₁.scomp θ (hd θ)).const_smul (1 / 2 : ℝ)
    change HasDerivAt T ((1 / 2 : ℝ) • ((2 : ℝ) • T₂ θ)) θ at h₂
    simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using h₂
  · refine ⟨ha''.continuous.comp (continuous_const.mul continuous_id), ?_⟩
    have hper := periodic_deriv ha 0
    simp only [zero_add] at hper
    simp only [T, mul_zero, hper]

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped _root_.Topology

namespace WP.V5.AmbientSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem integrate_angle_slice {U : Set ℝ} {F : ℝ → ℝ → E}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (U ×ˢ Icc 0 Real.pi))
    {t : ℝ} (ht : t ∈ U) : IntegrableOn (F t) (Icc 0 Real.pi) volume := by
  refine (hF.comp (continuous_const.prodMk continuous_id).continuousOn ?_).integrableOn_compact
    isCompact_Icc
  exact fun θ hθ => ⟨ht, hθ⟩

/-- Differentiate a family of original angular functions uniformly on
the compact interval of frame angles. -/
theorem hasDerivAt_angular_integral {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (F D : ℝ → ℝ → E)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (U ×ˢ Icc 0 Real.pi))
    (hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (U ×ˢ Icc 0 Real.pi))
    (hDeriv : ∀ s ∈ U, ∀ θ ∈ Icc 0 Real.pi, HasDerivAt (F · θ) (D s θ) s) :
    HasDerivAt (fun s => ∫ θ in Icc 0 Real.pi, F s θ)
      (∫ θ in Icc 0 Real.pi, D t θ) t := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 Real.pi)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ht)
  have hClosed : closedBall t (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hb
  have hBoundC : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2)
      (closedBall t (r / 2) ×ˢ Icc 0 Real.pi) :=
    hD.mono (Set.prod_mono hClosed Subset.rfl)
  have hCompact : IsCompact (closedBall t (r / 2) ×ˢ Icc 0 Real.pi) :=
    (isCompact_closedBall t (r / 2)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn hBoundC
  have hMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) ν := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (integrate_angle_slice hF hs).aestronglyMeasurable
  have hBound : ∀ᵐ θ ∂ν, ∀ s ∈ ball t (r / 2), ‖D s θ‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact fun s hs => hM (s, θ) ⟨ball_subset_closedBall hs, hθ⟩
  have hDerivative : ∀ᵐ θ ∂ν, ∀ s ∈ ball t (r / 2), HasDerivAt (F · θ) (D s θ) s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact fun s hs => hDeriv s (hClosed (ball_subset_closedBall hs)) θ hθ
  have hConst : Integrable (fun _ : ℝ => M) ν := integrableOn_const isCompact_Icc.measure_lt_top.ne
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds t (half_pos hr)) hMeas (integrate_angle_slice hF ht)
    (integrate_angle_slice hD ht).aestronglyMeasurable hBound hConst hDerivative).2

/-- In the divergence form of the Darboux equation, the angular derivative
integrates to zero on the original period interval. -/
theorem averaged_darboux_divergence {t : ℝ} (ht : 0 < t)
    (F D D₂ L : ℝ → ℝ → E) (T T₂ : ℝ → E) (w : ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Ioi 0 ×ˢ Icc 0 Real.pi))
    (hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2)
      (Ioi 0 ×ˢ Icc 0 Real.pi))
    (hD₂ : ContinuousOn (fun p : ℝ × ℝ => D₂ p.1 p.2)
      (Ioi 0 ×ˢ Icc 0 Real.pi))
    (hL : ContinuousOn (L t) (Icc 0 Real.pi))
    (hT₂ : ContinuousOn T₂ (Icc 0 Real.pi))
    (hFderiv : ∀ s > 0, ∀ θ ∈ Icc 0 Real.pi, HasDerivAt (F · θ) (D s θ) s)
    (hDderiv : ∀ s > 0, ∀ θ ∈ Icc 0 Real.pi, HasDerivAt (D · θ) (D₂ s θ) s)
    (hTderiv : ∀ θ ∈ Icc 0 Real.pi, HasDerivAt T (T₂ θ) θ)
    (hPeriodic : T Real.pi = T 0)
    (hEquation : ∀ θ ∈ Icc 0 Real.pi,
      Real.cosh t • D t θ + Real.sinh t • D₂ t θ = (-Real.sinh t) • L t θ + w • T₂ θ) :
    HasDerivAt (fun s => ∫ θ in Icc 0 Real.pi, F s θ) (∫ θ in Icc 0 Real.pi, D t θ) t ∧
      HasDerivAt (fun s => Real.sinh s • (∫ θ in Icc 0 Real.pi, D s θ))
        ((-Real.sinh t) • (∫ θ in Icc 0 Real.pi, L t θ)) t := by
  refine ⟨hasDerivAt_angular_integral isOpen_Ioi ht F D hF hD hFderiv, ?_⟩
  have hAngular : (∫ θ in Icc 0 Real.pi, T₂ θ) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hT : ∀ θ ∈ uIcc 0 Real.pi, HasDerivAt T (T₂ θ) θ := by
      simpa only [uIcc_of_le Real.pi_pos.le] using hTderiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hT
      (hT₂.intervalIntegrable_of_Icc Real.pi_pos.le), hPeriodic, sub_self]
  have hAvg := hasDerivAt_angular_integral isOpen_Ioi ht D D₂ hD hD₂ hDderiv
  have hProd := (Real.hasDerivAt_sinh t).smul hAvg
  convert hProd using 1
  symm
  let ν := (volume : Measure ℝ).restrict (Icc 0 Real.pi)
  have hDInt : Integrable (D t) ν := integrate_angle_slice hD ht
  have hD₂Int : Integrable (D₂ t) ν := integrate_angle_slice hD₂ ht
  have hLInt : Integrable (L t) ν := hL.integrableOn_compact isCompact_Icc
  have hT₂Int : Integrable T₂ ν := hT₂.integrableOn_compact isCompact_Icc
  calc
    _ = ∫ θ, Real.cosh t • D t θ + Real.sinh t • D₂ t θ ∂ν := by
      simpa only [Pi.smul_apply, Pi.add_apply, integral_smul, add_comm] using
        (integral_add (hDInt.smul (Real.cosh t)) (hD₂Int.smul (Real.sinh t))).symm
    _ = ∫ θ, (-Real.sinh t) • L t θ + w • T₂ θ ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact hEquation θ hθ
    _ = _ := by
      have hAngular' : (∫ θ, T₂ θ ∂ν) = 0 := hAngular
      simpa only [Pi.smul_apply, Pi.add_apply, integral_smul, hAngular', smul_zero, add_zero] using
        integral_add (hLInt.smul (-Real.sinh t)) (hT₂Int.smul w)

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set Metric MeasureTheory
open scoped ContDiff

namespace WP.V5.AmbientSpectral

private theorem abs_poincarePolarRadius_lt_one (t : ℝ) : |poincarePolarRadius t| < 1 := by
  rw [abs_lt]
  refine ⟨?_, poincarePolarRadius_lt_one t⟩
  unfold poincarePolarRadius
  apply (lt_div_iff₀ (by positivity : 0 < Real.exp t + 1)).2
  linarith only [Real.exp_pos t]

private theorem contDiff_poincarePolarRadius : ContDiff ℝ (⊤ : ℕ∞) poincarePolarRadius := by
  unfold poincarePolarRadius
  exact (Real.contDiff_exp.sub contDiff_const).div (Real.contDiff_exp.add contDiff_const)
    (fun t => by positivity)

private theorem contDiff_poincarePolarDirection : ContDiff ℝ (⊤ : ℕ∞) poincarePolarDirection := by
  unfold poincarePolarDirection
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem polarPoint_mem_ball (t φ : ℝ) :
    poincarePolarRadius t • poincarePolarDirection φ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, norm_poincarePolarDirection, mul_one]
  exact abs_poincarePolarRadius_lt_one t

private theorem contDiff_partialTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ × ℝ → E) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (fun s => G (s, p.2)) p.1) := by
  have hEq (p : ℝ × ℝ) : deriv (fun s => G (s, p.2)) p.1 = fderiv ℝ G p (1, 0) := by
    have hMap : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hG.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hMap).deriv
  simp only [hEq]
  exact (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp [ENat.coe_top_add_one])).clm_apply contDiff_const

/-- The local disk equation after taking the angular mean over the exact
frame angle interval. The supplied L is the positive Laplacian evaluated at
the same disk point, which the centered original chart identifies. -/
theorem disk_spherical_darboux_average (f : ℂ → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1))
    (L : ℝ → ℂ) {t : ℝ} (ht : 0 < t)
    (hContL : ContinuousOn L (Icc 0 Real.pi))
    (hLap : ∀ θ ∈ Icc 0 Real.pi, L θ =
      (-(poincarePolarScale t ^ 2) : ℝ) • Laplacian.laplacian f
        (poincarePolarRadius t • poincarePolarDirection (2 * θ))) :
    let F (s θ : ℝ) := f (poincarePolarRadius s • poincarePolarDirection (2 * θ))
    let D (s θ : ℝ) := deriv (F · θ) s
    HasDerivAt (fun s => ∫ θ in Icc 0 Real.pi, F s θ)
        (∫ θ in Icc 0 Real.pi, D t θ) t ∧
      HasDerivAt (fun s => Real.sinh s • (∫ θ in Icc 0 Real.pi, D s θ))
        ((-Real.sinh t) • (∫ θ in Icc 0 Real.pi, L θ)) t := by
  intro F D
  let D₂ (s θ : ℝ) := deriv (D · θ) s
  let a (φ : ℝ) := f (poincarePolarRadius t • poincarePolarDirection φ)
  let B (θ : ℝ) := (1 / 2 : ℝ) • deriv a (2 * θ)
  let B₂ (θ : ℝ) := deriv (deriv a) (2 * θ)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := by
    apply contDiffOn_univ.mp
    refine hf.comp ((contDiff_poincarePolarRadius.comp contDiff_fst).smul
      (contDiff_poincarePolarDirection.comp (contDiff_const.mul contDiff_snd))).contDiffOn ?_
    exact fun p _ => polarPoint_mem_ball p.1 (2 * p.2)
  have hD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry D) := contDiff_partialTime _ hF
  have hD₂ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry D₂) := contDiff_partialTime _ hD
  have ha : ContDiff ℝ 2 a := by
    apply contDiffOn_univ.mp
    have hPolarSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun φ =>
        poincarePolarRadius t • poincarePolarDirection φ) :=
      contDiff_poincarePolarDirection.const_smul (poincarePolarRadius t)
    have hPolar : ContDiff ℝ 2 (fun φ => poincarePolarRadius t • poincarePolarDirection φ) :=
      hPolarSmooth.of_le (by simp)
    exact (hf.of_le (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).comp hPolar.contDiffOn
      (fun φ _ => polarPoint_mem_ball t φ)
  obtain ⟨hB, hB₂, hBEnd⟩ := frameAngular_second_has_periodic_primitive f (poincarePolarRadius t) ha
  have hFDeriv (s θ : ℝ) : HasDerivAt (F · θ) (D s θ) s := by
    have h := hF.comp (contDiff_id.prodMk (contDiff_const (c := θ)))
    exact (h.differentiable (by simp) s).hasDerivAt
  have hDDeriv (s θ : ℝ) : HasDerivAt (D · θ) (D₂ s θ) s := by
    have h := hD.comp (contDiff_id.prodMk (contDiff_const (c := θ)))
    exact (h.differentiable (by simp) s).hasDerivAt
  have hEq (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) :
      Real.cosh t • D t θ + Real.sinh t • D₂ t θ =
        (-Real.sinh t) • L θ + (-(Real.sinh t)⁻¹) • B₂ θ := by
    have h := disk_darboux_pointwise f (hf.of_le (by simp)) ht (2 * θ)
    change Real.cosh t • D t θ + Real.sinh t • D₂ t θ =
      (Real.sinh t * poincarePolarScale t ^ 2) • Laplacian.laplacian f
        (poincarePolarRadius t • poincarePolarDirection (2 * θ)) - (Real.sinh t)⁻¹ • B₂ θ at h
    rw [h, hLap θ hθ, smul_smul, neg_mul_neg, sub_eq_add_neg, _root_.neg_smul]
  exact averaged_darboux_divergence ht F D D₂ (fun _ => L) B B₂ (-(Real.sinh t)⁻¹)
    hF.continuous.continuousOn hD.continuous.continuousOn hD₂.continuous.continuousOn
    hContL hB₂.continuousOn (fun s _ θ _ => hFDeriv s θ)
    (fun s _ θ _ => hDDeriv s θ) (fun θ _ => hB θ) hBEnd hEq

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff _root_.Topology ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "pSL" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

/-- The actual angular mean satisfies the pointwise radial time equation
with the literal descended positive Laplacian as its forcing. -/
theorem originalNativeAngularMean_darboux (u v : Q → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift l.group u) ActualPDE.upperHalfPlaneSet)
    (hv : Continuous v)
    (hLap : ∀ w : ℍ, ActualPDE.positiveHyperbolicExpression l.group u w = v (pSL w))
    (z : ℍ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.sinh s • deriv (fun r => originalNativeAngularMean Γ l r u (pSL z)) s)
      ((-Real.sinh t) • originalNativeAngularMean Γ l t v (pSL z)) t := by
  let ul := ActualPDE.zeroExtendedLift l.group u
  let f := centeredDiskFunction ul z
  let F (s θ : ℝ) := f (poincarePolarRadius s • poincarePolarDirection (2 * θ))
  let D (s θ : ℝ) := deriv (F · θ) s
  let L (s θ : ℝ) := v (pSL (modelFrame (z, θ) • axis s))
  let c := ((ENNReal.ofReal Real.pi)⁻¹).toReal
  let M (s : ℝ) := originalNativeAngularMean Γ l s u (pSL z)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball 0 1) := contDiffOn_centeredDiskFunction ul hu z
  have hF (s θ : ℝ) : F s θ = u (pSL (modelFrame (z, θ) • axis s)) := by
    change centeredDiskFunction ul z (poincarePolarRadius s • poincarePolarDirection (2 * θ)) = _
    rw [centeredDiskFunction_polar]
    have hPos : 0 < ((modelFrame (z, θ) • axis s : ℍ) : ℂ).im :=
      (modelFrame (z, θ) • axis s : ℍ).im_pos
    simp only [ul, ActualPDE.zeroExtendedLift, hPos, dite_eq_left]
  have hL (s : ℝ) : Continuous (L s) :=
    hv.comp ((WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group).comp
      ((continuous_modelFrame.comp (continuous_const.prodMk continuous_id)).smul continuous_const))
  have hP (s : ℝ) (hs : 0 < s) (θ : ℝ) : L s θ =
      (-(poincarePolarScale s ^ 2) : ℝ) • Laplacian.laplacian f
        (poincarePolarRadius s • poincarePolarDirection (2 * θ)) := by
    have he := positive_laplacian_centeredDisk_polar ul (hu.of_le (by simp)) z hs θ
    change _ = ActualPDE.positiveHyperbolicExpression l.group u (modelFrame (z, θ) • axis s) at he
    rw [hLap] at he
    exact he.symm
  have hNorm (s : ℝ) : M s = c • ∫ θ in Icc 0 Real.pi, F s θ := by
    simp only [M, originalNativeAngularMean_projection, ← hF, c, rotationAngleLaw,
      integral_smul_measure, integral_Icc_eq_integral_Ioc, integral_Ico_eq_integral_Ioc]
  have hNormL (s : ℝ) : originalNativeAngularMean Γ l s v (pSL z) =
      c • ∫ θ in Icc 0 Real.pi, L s θ := by
    simp only [originalNativeAngularMean_projection, c, L, rotationAngleLaw,
      integral_smul_measure, integral_Icc_eq_integral_Ioc, integral_Ico_eq_integral_Ioc]
  have hDisk (s : ℝ) (hs : 0 < s) :=
    disk_spherical_darboux_average f hf (L s) hs (hL s).continuousOn (fun θ _ => hP s hs θ)
  have hD (s : ℝ) (hs : 0 < s) : deriv M s = c • ∫ θ in Icc 0 Real.pi, D s θ := by
    have hFun : M = fun r => c • ∫ θ in Icc 0 Real.pi, F r θ := funext hNorm
    rw [hFun]
    exact ((hDisk s hs).1.const_smul c).deriv
  have hFlux := (hDisk t ht).2.const_smul c
  have hNearby : (fun s => c • (Real.sinh s • ∫ θ in Icc 0 Real.pi, D s θ)) =ᶠ[𝓝 t]
      (fun s => Real.sinh s • deriv M s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hD s hs, smul_comm]
  rw [hNormL]
  simpa only [smul_comm c (-Real.sinh t)] using hFlux.congr_of_eventuallyEq hNearby.symm

end WP.V5.AmbientSpectral
