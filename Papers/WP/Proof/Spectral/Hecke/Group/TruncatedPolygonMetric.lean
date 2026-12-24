import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! The height and metric estimates on the explicit Hecke polygon
coordinates used in the model-core argument of (K.20). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open UpperHalfPlane
open scoped UpperHalfPlane

/-- The exterior-of-circles inequalities in the Hecke strip force a
uniform lower height. The same calculation treats both funnel sides. -/
theorem hecke_polygon_core_lower_height (w : ℝ) (hw : 3≤w) (z : ℍ)
    (hx : |z.re|≤w/2) (hUnit : 1≤z.re^2+z.im^2)
    (hRight : w^2/4-1≤(z.re-w/2)^2+z.im^2)
    (hLeft : w^2/4-1≤(z.re+w/2)^2+z.im^2) :
    Real.sqrt 5/3≤z.im := by
  let x := |z.re|
  let y := z.im
  have hw0 : 0<w := by linarith
  have hx0 : 0≤x := abs_nonneg _
  have hx' : x≤w/2 := hx
  have hy : 0<y := z.im_pos
  have hX : x^2=z.re^2 := sq_abs _
  have hU : 1≤x^2+y^2 := by change 1≤x^2+z.im^2; rwa [hX]
  have hA : w*x-1≤x^2+y^2 := by
    by_cases hz : 0≤z.re
    · have he : x=z.re := abs_of_nonneg hz
      rw [he]
      dsimp only [y]
      nlinarith [hRight]
    · have he : x=-z.re := abs_of_nonpos (le_of_not_ge hz)
      rw [he]
      dsimp only [y]
      nlinarith [hLeft]
  let a := 2/w
  have ha : 0<a := by unfold a; positivity
  have hwa : w*a=2 := by unfold a; field_simp
  have ha' : a≤2/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hw
  have ha'' : a^2≤4/9 := by nlinarith [pow_le_pow_left₀ ha.le ha' 2]
  have hYsq : 5/9≤y^2 := by
    by_cases h : x≤a
    · have hx_sq := (pow_le_pow_left₀ hx0 h 2).trans ha''
      linarith
    · have hxa : a≤x := le_of_lt (lt_of_not_ge h)
      have hwx : 0≤w-x-a := by
        nlinarith [hx',hxa]
      have hMul : 0≤(x-a)*(w-x-a) := mul_nonneg (sub_nonneg.mpr hxa) hwx
      nlinarith
  have hs : (Real.sqrt 5/3)^2=5/9 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  apply (sq_le_sq₀ (by positivity : 0≤Real.sqrt 5/3) hy.le).mp
  rwa [hs]

/-- The entire truncated coordinate rectangle lies within logarithmic
distance of the point i, for the metric of the original H² model. -/
theorem hecke_truncated_rectangle_dist_I (w : ℝ) (hw : 3≤w) (z : ℍ)
    (hx : |z.re|≤w/2) (hy₀ : 1/2≤z.im) (hy₁ : z.im≤4*w) :
    dist z UpperHalfPlane.I ≤ Real.log 36+2*Real.log w := by
  have hw₀ : 0<w := by linarith
  have hw₁ : 1≤w := by linarith
  have hx2 : z.re^2≤w^2/4 := by
    have h := pow_le_pow_left₀ (abs_nonneg z.re) hx 2
    rw [sq_abs,div_pow] at h
    norm_num at h
    exact h
  have hyA : |z.im-1|≤4*w := abs_le.mpr ⟨by linarith,by linarith⟩
  have hy2 : (z.im-1)^2≤16*w^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (z.im-1)) hyA 2
    rw [sq_abs,mul_pow] at h
    norm_num at h
    exact h
  have hFlat : dist (z:ℂ) ((UpperHalfPlane.I:ℍ):ℂ)^2=z.re^2+(z.im-1)^2 := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,coe_I,Complex.I_re,Complex.I_im,sub_zero,pow_two]
    rfl
  have hC : Real.cosh (dist z UpperHalfPlane.I)≤18*w^2 := by
    rw [UpperHalfPlane.cosh_dist,hFlat,show (UpperHalfPlane.I:ℍ).im=1 by rfl,mul_one]
    have hNum : 0≤z.re^2+(z.im-1)^2 := by positivity
    have hh : (z.re^2+(z.im-1)^2)/(2*z.im)≤z.re^2+(z.im-1)^2 :=
      div_le_self hNum (by linarith)
    nlinarith [sq_nonneg (w-1)]
  let b := Real.log (36*w^2)
  have hb : 0≤b := Real.log_nonneg (by nlinarith [sq_nonneg (w-1)])
  have hB : 18*w^2≤Real.cosh b := by
    have hE : Real.exp b=36*w^2 := Real.exp_log (by positivity)
    rw [Real.cosh_eq,hE]
    linarith [Real.exp_pos (-b)]
  have hd : dist z UpperHalfPlane.I≤b := by
    have h := Real.cosh_le_cosh.mp (hC.trans hB)
    rwa [abs_of_nonneg dist_nonneg,abs_of_nonneg hb] at h
  have hEq : b=Real.log 36+2*Real.log w := by
    unfold b
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
  rwa [hEq] at hd

/-- The complete raw metric conclusion on a Hecke-strip representative
lying outside the two funnel circles and below the prescribed horocycle. -/
theorem hecke_truncated_polygon_dist_I (w : ℝ) (hw : 3≤w) (z : ℍ)
    (hx : |z.re|≤w/2) (hUnit : 1≤z.re^2+z.im^2)
    (hRight : w^2/4-1≤(z.re-w/2)^2+z.im^2)
    (hLeft : w^2/4-1≤(z.re+w/2)^2+z.im^2) (hy : z.im≤4*w) :
    dist z UpperHalfPlane.I ≤ Real.log 36+2*Real.log w := by
  apply hecke_truncated_rectangle_dist_I w hw z hx _ hy
  refine le_trans ?_ (hecke_polygon_core_lower_height w hw z hx hUnit hRight hLeft)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  nlinarith [Real.sqrt_nonneg 5]

end WP.V5.Spectral.HeckeIndexTwoProof
