import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRoofSupport

/-! The support planes along a physical geodesic segment are exactly the
positive interpolation of the support planes at its true ends. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set
open scoped UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

/-- The inverse-height support planes along a true H² segment interpolate
the two endpoint planes in the Klein chart. The interpolation weights
account for the different actual endpoint levels. -/
theorem originKleinSupportPlane_geodesic_segment (z₀ z₁ z : ℍ) (h₀ h₁ : ℝ)
    (h₀pos : 0 < h₀) (h₁pos : 0 < h₁)
    (hz : klein z ∈ segment ℝ (klein z₀) (klein z₁)) :
    ∃ (h : ℝ) (a b : ℝ), 0 < h ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧
      ∀ q : ℂ, originKleinSupportPlane z h q =
        a*originKleinSupportPlane z₀ h₀ q+b*originKleinSupportPlane z₁ h₁ q := by
  obtain ⟨s,t,hs,ht,hst,he⟩ := hz
  let c (v : ℍ) := kleinDenom v/v.im
  let A := c z₀/h₀
  let B := c z₁/h₁
  let K := s/A+t/B
  let h := c z*K
  let a := (s/A)/K
  let b := (t/B)/K
  have hc (v : ℍ) : 0 < c v := div_pos (kleinDenom_pos v) v.im_pos
  have hA : 0 < A := div_pos (hc z₀) h₀pos
  have hB : 0 < B := div_pos (hc z₁) h₁pos
  have hS : 0 ≤ s/A := div_nonneg hs hA.le
  have hT : 0 ≤ t/B := div_nonneg ht hB.le
  have hK : 0 < K := by
    by_cases h : s = 0
    · have h' : 0 < t := by linarith only [hst,h]
      exact add_pos_of_nonneg_of_pos hS (div_pos h' hB)
    · exact add_pos_of_pos_of_nonneg (div_pos (lt_of_le_of_ne hs (Ne.symm h)) hA) hT
  have ha : 0 ≤ a := div_nonneg hS hK.le
  have hb : 0 ≤ b := div_nonneg hT hK.le
  have hAB : a+b = 1 := by
    dsimp only [a,b]
    rw [←add_div,show s/A+t/B = K from rfl,div_self hK.ne']
  have h' : c z/h = 1/K := by
    dsimp only [h]
    field_simp [(hc z).ne',hK.ne']
  have ha' : a*A = s/K := by dsimp only [a]; field_simp [hA.ne',hK.ne']
  have hb' : b*B = t/K := by dsimp only [b]; field_simp [hB.ne',hK.ne']
  have hRe := congrArg Complex.re he
  have hIm := congrArg Complex.im he
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hRe hIm
  refine ⟨h,a,b,mul_pos (hc z) hK,ha,hb,hAB,fun q => ?_⟩
  have hLin (v : ℍ) (k : ℝ) : originKleinSupportPlane v k q =
      (c v/k)*(1-((klein v).re*q.re+(klein v).im*q.im)) := by
    simp only [originKleinSupportPlane,c,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,div_eq_mul_inv]
    ring
  rw [hLin,hLin,hLin,h',←hRe,←hIm]
  change (1/K)*(1-((s*(klein z₀).re+t*(klein z₁).re)*q.re+
      (s*(klein z₀).im+t*(klein z₁).im)*q.im)) =
    a*(A*(1-((klein z₀).re*q.re+(klein z₀).im*q.im)))+
    b*(B*(1-((klein z₁).re*q.re+(klein z₁).im*q.im)))
  rw [←mul_assoc a,←mul_assoc b,ha',hb']
  simp only [div_eq_mul_inv]
  linear_combination -(K⁻¹)*hst

/-- A positive support plane in the convex hull of the endpoint planes
comes from the same physical Klein geodesic segment. -/
theorem originKleinSupportPlane_combo_mem_geodesic_segment (z₀ z₁ z : ℍ) (h₀ h₁ h : ℝ)
    (h₀pos : 0 < h₀) (h₁pos : 0 < h₁) (hPos : 0 < h)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hMix : ∀ q : ℂ, originKleinSupportPlane z h q =
      a*originKleinSupportPlane z₀ h₀ q+b*originKleinSupportPlane z₁ h₁ q) :
    klein z ∈ segment ℝ (klein z₀) (klein z₁) := by
  let c (w : ℍ) (k : ℝ) := (kleinDenom w/w.im)/k
  let C₀ := c z₀ h₀
  let C₁ := c z₁ h₁
  let C := c z h
  have hC₀ : 0 < C₀ := div_pos (div_pos (kleinDenom_pos _) z₀.im_pos) h₀pos
  have hC₁ : 0 < C₁ := div_pos (div_pos (kleinDenom_pos _) z₁.im_pos) h₁pos
  have hC : 0 < C := div_pos (div_pos (kleinDenom_pos _) z.im_pos) hPos
  have he (w : ℍ) (k : ℝ) (q : ℂ) : originKleinSupportPlane w k q =
      c w k * (1-((klein w).re*q.re+(klein w).im*q.im)) := by
    simp only [originKleinSupportPlane,c,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,div_eq_mul_inv]
    ring
  have hSum : C = a*C₀+b*C₁ := by
    have H := hMix 0
    rw [he,he,he] at H
    simpa only [Complex.zero_re,Complex.zero_im,mul_zero,add_zero,sub_zero,mul_one]
      using H
  have hRe : C*(klein z).re = a*C₀*(klein z₀).re+b*C₁*(klein z₁).re := by
    have H := hMix 1
    rw [he,he,he] at H
    simp only [Complex.one_re,Complex.one_im,mul_one,mul_zero,add_zero] at H
    change C*(1-(klein z).re) = a*(C₀*(1-(klein z₀).re))+
      b*(C₁*(1-(klein z₁).re)) at H
    linear_combination hSum-H
  have hIm : C*(klein z).im = a*C₀*(klein z₀).im+b*C₁*(klein z₁).im := by
    have H := hMix Complex.I
    rw [he,he,he] at H
    simp only [Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add] at H
    change C*(1-(klein z).im) = a*(C₀*(1-(klein z₀).im))+
      b*(C₁*(1-(klein z₁).im)) at H
    linear_combination hSum-H
  refine ⟨a*C₀/C,b*C₁/C,div_nonneg (mul_nonneg ha hC₀.le) hC.le,
    div_nonneg (mul_nonneg hb hC₁.le) hC.le,?_,?_⟩
  · rw [←add_div,←hSum,div_self hC.ne']
  · apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    · field_simp [hC.ne']
      linear_combination -hRe
    · field_simp [hC.ne']
      linear_combination -hIm


end WP.V5.Brownian.BC
