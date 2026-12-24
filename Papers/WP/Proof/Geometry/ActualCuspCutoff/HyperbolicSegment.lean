import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius

/-! The original upper half-plane minimizing segment is smooth in the
actual complex chart and has exactly its hyperbolic metric speed. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicGaussBonnet WP.V5.Spectral.FilledWeightCocycle
open Set
open scoped UpperHalfPlane MatrixGroups

private theorem axis_affine_hasDerivAt (a v t : ℝ) :
    HasDerivAt (fun s : ℝ => (axis (a+s*v) : ℂ))
      (((Real.exp (a+t*v)*v : ℝ) : ℂ)*Complex.I) t := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (a+s*v)) (Real.exp (a+t*v)*v) t := by
    simpa only [id_eq,one_mul] using
      (((hasDerivAt_id t).mul_const v).const_add a).exp
  convert h.ofReal_comp.mul_const Complex.I using 1
  funext s
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, axis_re, axis_im, mul_zero, mul_one, sub_zero, add_zero]

private theorem framed_axis_affine_speed (P : SL(2,ℝ)) (a v t : ℝ) :
    let ζ (s : ℝ) := ((P • axis (a+s*v) : ℍ) : ℂ)
    ‖fderiv ℝ ζ t 1‖ = (ζ t).im*|v| := by
  let Z (s : ℝ) := axis (a+s*v)
  let ζ (s : ℝ) := mobiusComplex P (Z s : ℂ)
  let z := Z t
  have hm : AnalyticAt ℂ (mobiusComplex P) (z : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) z
  have hd := (hm.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t
    (axis_affine_hasDerivAt a v t).hasFDerivAt
  have hF : fderiv ℝ ζ t 1 =
      (((Real.exp (a+t*v)*v : ℝ) : ℂ)*Complex.I)*deriv (mobiusComplex P) (z : ℂ) := by
    change (fderiv ℝ (mobiusComplex P ∘ fun s => (axis (a+s*v) : ℂ)) t) 1 = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  have hJ : ‖deriv (mobiusComplex P) (z : ℂ)‖ = (P • z).im/z.im := by
    apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (P • z).im_pos.le z.im_pos.le)).mp
    have h := mobius_hyperbolic_weight P z
    field_simp [z.im_ne_zero,(P • z).im_ne_zero] at h ⊢
    linarith only [h]
  have hζ : ζ = fun s => ((P • axis (a+s*v) : ℍ) : ℂ) := by
    funext s
    simp only [ζ, Z, mobiusComplex, UpperHalfPlane.ofComplex_apply]
  dsimp only
  rw [←hζ]
  rw [hF, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _),mul_one,hJ]
  change Real.exp (a+t*v)*|v| * ((P • z).im/z.im) = (P • z).im*|v|
  have hz : z.im = Real.exp (a+t*v) := rfl
  rw [hz]
  field_simp [Real.exp_ne_zero]

/-- The genuine axis segment in a fixed actual normalizing frame. -/
def originalAxisSegment (P : SL(2,ℝ)) (z w : ℍ) (t : ℝ) : ℍ :=
  let a := Real.log (P • z).im
  let b := Real.log (P • w).im
  P⁻¹ • axis (a+t*(b-a))

/-- An explicit original geodesic when the two endpoints have been
moved to the same vertical axis. -/
theorem originalAxisSegment_spec (P : SL(2,ℝ)) (z w : ℍ)
    (hz : (P • z).re = 0) (hw : (P • w).re = 0) :
    let γ := originalAxisSegment P z w
    γ 0 = z ∧ γ 1 = w ∧ ContDiff ℝ 1 (fun t => (γ t : ℂ)) ∧
    (∀ s t : ℝ, dist (γ s) (γ t) = |s-t| * dist z w) ∧
    ∀ t : ℝ, ‖fderiv ℝ (fun s => (γ s : ℂ)) t 1‖ = (γ t).im*dist z w := by
  let a := Real.log (P • z).im
  let b := Real.log (P • w).im
  let v := b-a
  let γ (t : ℝ) : ℍ := P⁻¹ • axis (a+t*v)
  have ha : axis a = P • z := UpperHalfPlane.ext_re_im hz.symm (Real.exp_log (P • z).im_pos)
  have hb : axis b = P • w := UpperHalfPlane.ext_re_im hw.symm (Real.exp_log (P • w).im_pos)
  have h0 : γ 0 = z := by
    simp only [γ,zero_mul,add_zero,ha,inv_smul_smul]
  have h1 : γ 1 = w := by
    rw [show γ 1 = P⁻¹ • axis b by simp [γ,v,add_sub_cancel]]
    exact hb ▸ inv_smul_smul P w
  have hDist : dist z w = |v| := by
    rw [←(isometry_smul ℍ P).dist_eq z w,←ha,←hb,isometry_axis.dist_eq,Real.dist_eq]
    exact abs_sub_comm _ _
  change γ 0 = z ∧ γ 1 = w ∧ ContDiff ℝ 1 (fun t => (γ t : ℂ)) ∧
    (∀ s t : ℝ, dist (γ s) (γ t) = |s-t| * dist z w) ∧
    ∀ t : ℝ, ‖fderiv ℝ (fun s => (γ s : ℂ)) t 1‖ = (γ t).im*dist z w
  refine ⟨h0,h1,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    let ζ (s : ℝ) : ℂ := ((Real.exp (a+s*v) : ℝ) : ℂ)*Complex.I
    have he : ContDiff ℝ 1 (fun s : ℝ => Real.exp (a+s*v)) := by fun_prop
    have hζ : ContDiff ℝ 1 ζ :=
      (Complex.ofRealCLM.contDiff.comp he).mul contDiff_const
    have hEq (s : ℝ) : ζ s = (axis (a+s*v) : ℂ) := by
      apply Complex.ext <;> simp only [ζ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im, axis_re, axis_im, mul_zero, mul_one, sub_zero, add_zero]
    have hm : ContDiffAt ℝ 1 (mobiusComplex P⁻¹) (ζ t) := by
      rw [hEq]
      exact ((UpperHalfPlane.analyticAt_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp) (axis (a+t*v))).contDiffAt).restrict_scalars ℝ
    have hcomp := hm.comp t hζ.contDiffAt
    convert hcomp using 1
    funext s
    simp only [Function.comp_apply,hEq,γ,mobiusComplex,UpperHalfPlane.ofComplex_apply]
  · intro s t
    change dist (P⁻¹ • axis (a+s*v)) (P⁻¹ • axis (a+t*v)) = _
    rw [(isometry_smul ℍ P⁻¹).dist_eq,isometry_axis.dist_eq,Real.dist_eq,hDist]
    rw [show a+s*v-(a+t*v) = (s-t)*v by ring,abs_mul]
  · intro t
    rw [hDist]
    exact framed_axis_affine_speed P⁻¹ a v t

/-- A genuine constant-speed hyperbolic segment, global in its real
parameter, with the exact speeds and endpoint distances in the SAME
original metric. -/
theorem smooth_original_hyperbolic_segment_pairwise (z w : ℍ) :
    ∃ γ : ℝ → ℍ, γ 0 = z ∧ γ 1 = w ∧
      ContDiff ℝ 1 (fun t => (γ t : ℂ)) ∧
      (∀ s t : ℝ, dist (γ s) (γ t) = |s-t| * dist z w) ∧
      ∀ t : ℝ, ‖fderiv ℝ (fun s => (γ s : ℂ)) t 1‖ = (γ t).im*dist z w := by
  obtain ⟨P,hz,hw⟩ := canonical_exists_pair_vertical z w
  exact ⟨originalAxisSegment P z w,originalAxisSegment_spec P z w hz hw⟩

theorem smooth_original_hyperbolic_segment (z w : ℍ) :
    ∃ γ : ℝ → ℍ, γ 0 = z ∧ γ 1 = w ∧
      ContDiff ℝ 1 (fun t => (γ t : ℂ)) ∧
      (∀ t : ℝ, dist (γ 0) (γ t) = |t| * dist z w) ∧
      ∀ t : ℝ, ‖fderiv ℝ (fun s => (γ s : ℂ)) t 1‖ = (γ t).im*dist z w := by
  obtain ⟨γ,h₀,h₁,hSmooth,hMetric,hSpeed⟩ := smooth_original_hyperbolic_segment_pairwise z w
  exact ⟨γ,h₀,h₁,hSmooth,fun t => by simpa only [zero_sub,abs_neg] using hMetric 0 t,hSpeed⟩

end WP.V5.Spectral.PlanarCutoffs
