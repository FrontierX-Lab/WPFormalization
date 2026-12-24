import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange

/-! The original Iwasawa variables in Huang's pretrace normalization.
The actual half-plane area is pulled back through (v exp(u/2), exp u). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open MeasureTheory Set
open scoped UpperHalfPlane ENNReal

private def iwasawaPlane (p : ℝ × ℝ) : ℝ × ℝ := (Real.exp (p.1/2)*p.2,Real.exp p.1)

/-- The point with `(x,y) = (exp(u/2)*v, exp u)` in the literal half-plane. -/
def iwasawaPoint (p : ℝ × ℝ) : ℍ :=
  ⟨((iwasawaPlane p).1:ℂ)+((iwasawaPlane p).2:ℂ)*Complex.I,by
    simp only [iwasawaPlane,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
    exact Real.exp_pos _⟩

@[simp] theorem iwasawaPoint_re (p : ℝ × ℝ) : (iwasawaPoint p).re = Real.exp (p.1/2)*p.2 := by
  simp only [iwasawaPoint,iwasawaPlane,UpperHalfPlane.re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]

@[simp] theorem iwasawaPoint_im (p : ℝ × ℝ) : (iwasawaPoint p).im = Real.exp p.1 := by
  simp only [iwasawaPoint,iwasawaPlane,UpperHalfPlane.im,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,add_zero,zero_add]

theorem iwasawaPoint_surjective : Function.Surjective iwasawaPoint := by
  intro z
  refine ⟨(Real.log z.im,z.re / Real.exp (Real.log z.im / 2)),?_⟩
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change (iwasawaPoint _).re = z.re
    rw [iwasawaPoint_re]
    dsimp only
    field_simp
  · change (iwasawaPoint _).im = z.im
    rw [iwasawaPoint_im,Real.exp_log z.im_pos]

private theorem iwasawaPlane_injective : Function.Injective iwasawaPlane := by
  intro p q h
  have hY : p.1 = q.1 := Real.exp_injective (congrArg Prod.snd h)
  have hX := congrArg Prod.fst h
  change Real.exp (p.1/2)*p.2 = Real.exp (q.1/2)*q.2 at hX
  rw [hY] at hX
  exact Prod.ext hY (mul_left_cancel₀ (Real.exp_ne_zero _) hX)

theorem iwasawaPoint_continuous : Continuous iwasawaPoint := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : ℝ × ℝ =>
    ((Real.exp (p.1/2)*p.2:ℝ):ℂ)+((Real.exp p.1:ℝ):ℂ)*Complex.I)
  fun_prop

private def iwasawaPlaneFDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.exp (p.1/2)*p.2/2,Real.exp (p.1/2);Real.exp p.1,0]).toContinuousLinearMap

private theorem hasFDerivAt_iwasawaPlane (p : ℝ × ℝ) :
    HasFDerivAt iwasawaPlane (iwasawaPlaneFDeriv p) p := by
  have hd : Differentiable ℝ iwasawaPlane := by unfold iwasawaPlane; fun_prop
  have hF := (hd p).hasFDerivAt
  have hu := hF.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hv := hF.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h1 : fderiv ℝ iwasawaPlane p (1,0) = (Real.exp (p.1/2)*p.2/2,Real.exp p.1) := by
    apply hu.unique
    have hFst := (((hasDerivAt_id p.1).div_const (2:ℝ)).exp.mul_const p.2)
    change HasDerivAt (fun u : ℝ => (Real.exp (u/2)*p.2,Real.exp u))
      (Real.exp (p.1/2)*p.2/2,Real.exp p.1) p.1
    convert hFst.prodMk (Real.hasDerivAt_exp p.1) using 1
    congr 1
    simp only [id_eq]
    ring
  have h2 : fderiv ℝ iwasawaPlane p (0,1) = (Real.exp (p.1/2),0) := by
    apply hv.unique
    have hFst := ((hasDerivAt_id p.2).const_mul (Real.exp (p.1/2)))
    change HasDerivAt (fun v : ℝ => (Real.exp (p.1/2)*v,Real.exp p.1))
      (Real.exp (p.1/2),0) p.2
    simpa only [id_eq,mul_one] using hFst.prodMk (hasDerivAt_const p.2 (Real.exp p.1))
  have hm1 : iwasawaPlaneFDeriv p (1,0) = (Real.exp (p.1/2)*p.2/2,Real.exp p.1) := by
    ext <;> simp [iwasawaPlaneFDeriv,Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hm2 : iwasawaPlaneFDeriv p (0,1) = (Real.exp (p.1/2),0) := by
    ext <;> simp [iwasawaPlaneFDeriv,Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have heq : fderiv ℝ iwasawaPlane p = iwasawaPlaneFDeriv p := by
    apply ContinuousLinearMap.ext
    intro q
    have hq : q = q.1 • (1,0) + q.2 • (0,1) := by ext <;> simp
    calc
      fderiv ℝ iwasawaPlane p q =
          q.1 • fderiv ℝ iwasawaPlane p (1,0) + q.2 • fderiv ℝ iwasawaPlane p (0,1) := by
        conv_lhs => rw [hq]
        rw [map_add,map_smul,map_smul]
      _ = q.1 • iwasawaPlaneFDeriv p (1,0) + q.2 • iwasawaPlaneFDeriv p (0,1) := by
        rw [h1,h2,hm1,hm2]
      _ = iwasawaPlaneFDeriv p q := by
        conv_rhs => rw [hq]
        rw [map_add,map_smul,map_smul]
  rw [← heq]
  exact hF

private theorem det_iwasawaPlaneFDeriv (p : ℝ × ℝ) :
    (iwasawaPlaneFDeriv p).det = -(Real.exp (p.1/2)*Real.exp p.1) := by
  simp [iwasawaPlaneFDeriv,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]

/-- The physical area element is `exp(-u/2) du dv` in these variables. -/
def iwasawaArea : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal (Real.exp (-p.1/2)))

/-- Change of variables to the same hyperbolic measure on the true H². -/
theorem iwasawaPoint_measurePreserving : MeasurePreserving iwasawaPoint iwasawaArea volume := by
  refine ⟨iwasawaPoint_continuous.measurable,?_⟩
  ext T hT
  rw [Measure.map_apply iwasawaPoint_continuous.measurable hT]
  let S := iwasawaPoint ⁻¹' T
  have hS : MeasurableSet S := iwasawaPoint_continuous.measurable hT
  change iwasawaArea S = volume T
  have hT' : iwasawaPoint '' S = T := Set.image_preimage_eq _ iwasawaPoint_surjective
  rw [← hT',iwasawaArea,withDensity_apply _ hS,UpperHalfPlane.volume_eq_lintegral]
  have he : UpperHalfPlane.coe '' (iwasawaPoint '' S) =
      Complex.measurableEquivRealProd.symm '' (iwasawaPlane '' S) := by
    rw [image_image,image_image]
    congr 1
    funext q
    apply Complex.ext
    · exact iwasawaPoint_re q
    · exact iwasawaPoint_im q
  rw [he,← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
      (fun p _ => (hasFDerivAt_iwasawaPlane p).hasFDerivWithinAt) iwasawaPlane_injective.injOn]
  apply setLIntegral_congr_fun hS
  intro p _
  symm
  dsimp only
  rw [WP.Geometry.HyperbolicArea.density_eq_ofReal, det_iwasawaPlaneFDeriv,abs_neg,
    abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  change Real.exp (p.1/2)*Real.exp p.1*(1/(Real.exp p.1)^2) = Real.exp (-p.1/2)
  rw [show Real.exp (-p.1/2) = Real.exp (p.1/2)/Real.exp p.1 by rw [← Real.exp_sub]; congr 1; ring]
  field_simp

/-- Exact displacement from the point `i` in the (5.15) variables. -/
theorem iwasawa_cosh_dist_I (p : ℝ × ℝ) :
    Real.cosh (dist UpperHalfPlane.I (iwasawaPoint p)) = Real.cosh p.1+p.2^2/2 := by
  rw [dist_comm,UpperHalfPlane.cosh_dist]
  have hFlat : dist ((iwasawaPoint p:ℍ):ℂ) (UpperHalfPlane.I:ℂ)^2 =
      (Real.exp (p.1/2)*p.2)^2+(Real.exp p.1-1)^2 := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,UpperHalfPlane.coe_I,Complex.I_re,Complex.I_im,sub_zero]
    change (iwasawaPoint p).re * (iwasawaPoint p).re +
      ((iwasawaPoint p).im-1)*((iwasawaPoint p).im-1) = _
    simp only [iwasawaPoint_re,iwasawaPoint_im]
    ring
  rw [hFlat,iwasawaPoint_im,show (UpperHalfPlane.I:ℍ).im=1 by rfl,mul_one,Real.cosh_eq,Real.exp_neg]
  have hE : Real.exp (p.1/2)^2 = Real.exp p.1 := by
    rw [pow_two,←Real.exp_add,show p.1/2+p.1/2=p.1 by ring]
  rw [mul_pow,hE]
  field_simp
  ring

end WP.V5.AmbientSpectral
