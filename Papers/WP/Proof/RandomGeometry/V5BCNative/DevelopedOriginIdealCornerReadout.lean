import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSeamCorners
import Papers.WP.Proof.Geometry.KleinVerticalSideTails

/-! The genuine ideal endpoint can be read from two finite developed
points in one frame. The formula uses measurable real arithmetic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.RetainedSides

namespace WP.V5.Brownian.BC

/-- The positive intersection of the oriented Klein line with the unit
circle, expressed in the two supplied finite points. -/
def idealCornerFromTwoPoints (u v : ℍ) : ℂ :=
  let p := klein u
  let d := klein v-p
  let a := ‖d‖^2
  let b := p.re*d.re+p.im*d.im
  let c := ‖p‖^2-1
  p+((Real.sqrt (b^2-a*c)-b)/a) • d

theorem measurable_idealCornerFromTwoPoints :
    Measurable (fun q : ℍ × ℍ => idealCornerFromTwoPoints q.1 q.2) := by
  unfold idealCornerFromTwoPoints
  have hp : Measurable (fun q : ℍ × ℍ => klein q.1) := continuous_klein.measurable.comp measurable_fst
  have hw : Measurable (fun q : ℍ × ℍ => klein q.2) := continuous_klein.measurable.comp measurable_snd
  have hd := hw.sub hp
  have ha := hd.norm.pow_const 2
  have hb := ((Complex.continuous_re.measurable.comp hp).mul
    (Complex.continuous_re.measurable.comp hd)).add
      ((Complex.continuous_im.measurable.comp hp).mul (Complex.continuous_im.measurable.comp hd))
  have hc := (hp.norm.pow_const 2).sub_const 1
  exact hp.add ((((Real.continuous_sqrt.measurable.comp
    ((hb.pow_const 2).sub (ha.mul hc))).sub hb).div ha).smul hd)

/-- On the actual oriented line from the images of (i) and (2i), the
readout gives the original ideal image of infinity. -/
theorem idealCornerFromTwoPoints_smul (A : SL(2,ℝ)) :
    idealCornerFromTwoPoints (A • UpperHalfPlane.I) (A • (⟨⟨0,2⟩,by norm_num⟩:ℍ)) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I := by
  let v : ℍ := ⟨⟨0,2⟩,by norm_num⟩
  let p := klein (A • UpperHalfPlane.I)
  let w := klein (A • v)
  let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I
  let d := w-p
  let a := ‖d‖^2
  let b := p.re*d.re+p.im*d.im
  let c := ‖p‖^2-1
  have hI : klein UpperHalfPlane.I = 0 := by
    apply Complex.ext <;> norm_num [klein,kleinDenom,UpperHalfPlane.I_re,UpperHalfPlane.I_im]
  have hv : klein v = (3/5:ℝ) • Complex.I := by
    apply Complex.ext <;> norm_num [v,klein,kleinDenom,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have hSegment : klein v ∈ segment ℝ (klein UpperHalfPlane.I) Complex.I := by
    exact ⟨2/5,3/5,by norm_num,by norm_num,by norm_num,by rw [hI,hv,smul_zero,zero_add]⟩
  have hS := (kleinAction_mem_segment_iff (Matrix.SpecialLinearGroup.mapGL ℝ A)
    (klein UpperHalfPlane.I) Complex.I (klein v) (klein_norm_lt_one _).le
    (by simp) (klein_norm_lt_one _).le).mpr hSegment
  rw [kleinAction_klein,kleinAction_klein] at hS
  obtain ⟨α,β,hα,hβ,hSum,hEq⟩ : w ∈ segment ℝ p q := hS
  have hw : w ≠ p := by
    intro he
    have hx : A • v = A • UpperHalfPlane.I := klein_injective he
    have hc := congrArg (fun z : ℍ => A⁻¹ • z) hx
    simp only [inv_smul_smul] at hc
    have hy := congrArg UpperHalfPlane.im hc
    norm_num [v,UpperHalfPlane.I_im] at hy
  have hB : 0 < β := lt_of_le_of_ne hβ (by
    intro he
    have hZero : β = 0 := he.symm
    rw [hZero,add_zero] at hSum
    rw [hZero,hSum,zero_smul,one_smul,add_zero] at hEq
    exact hw hEq.symm)
  let s := 1/β
  have hs : 0 < s := one_div_pos.mpr hB
  have hD : β • (q-p) = d := by
    change β • (q-p) = w-p
    rw [smul_sub,←hEq,show α = 1-β by linarith only [hSum],sub_smul,one_smul]
    abel
  have hLine : q = p+s • d := by
    rw [←hD,smul_smul,show s*β = 1 from one_div_mul_cancel hB.ne',one_smul]
    abel
  have hQ : ‖q‖ = 1 := by
    change ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I‖ = 1
    rw [←inv_inv A,←originKleinPole_eq_actual_ideal_point]
    exact originKleinPole_norm _
  have hA : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
  have hC : c < 0 := by
    have h := klein_norm_lt_one (A • UpperHalfPlane.I)
    change ‖p‖ < 1 at h
    have hp := sq_lt_sq₀ (norm_nonneg p) zero_le_one |>.mpr h
    dsimp only [c]
    linarith only [hp]
  have hCircle : a*s^2+2*b*s+c = 0 := by
    have he := congrArg (fun u : ℝ => u^2) hQ
    rw [hLine,Complex.sq_norm,Complex.normSq_apply,one_pow] at he
    simp only [a,b,c,Complex.sq_norm,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at he ⊢
    linear_combination he
  have hProd : 0 < s*(a*s+2*b) := by nlinarith only [hCircle,hC]
  have hSign : 0 < a*s+b := by
    have hPos := pos_of_mul_pos_right hProd hs.le
    linarith only [hPos,mul_pos hA hs]
  have hDisc : b^2-a*c = (a*s+b)^2 := by linear_combination -a*hCircle
  have hRoot : (Real.sqrt (b^2-a*c)-b)/a = s := by
    rw [hDisc,Real.sqrt_sq hSign.le]
    exact (div_eq_iff hA.ne').mpr (by ring)
  change p+((Real.sqrt (b^2-a*c)-b)/a) • d = q
  rw [hRoot,←hLine]

end WP.V5.Brownian.BC
