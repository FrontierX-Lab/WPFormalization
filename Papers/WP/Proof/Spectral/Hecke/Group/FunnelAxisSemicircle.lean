import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Spectral.Hecke.Group.TruncatedPolygonMetric
import Papers.WP.Proof.Spectral.Hecke.Definitions

/-! Literal semicircle of the actual two-parabolic funnel peripheral. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open UpperHalfPlane Set
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups

private theorem cosh_dist_mobius_displacement (g : SL(2,ℝ)) (z : ℍ) :
    Real.cosh (dist z (g • z)) =
      1+Complex.normSq ((g 1 0 : ℂ)*(z:ℂ)^2+
        ((g 1 1-g 0 0 : ℝ):ℂ)*(z:ℂ)-(g 0 1 : ℂ))/(2*z.im^2) := by
  let n : ℂ := (g 0 0 : ℂ)*(z:ℂ)+(g 0 1 : ℂ)
  let d : ℂ := (g 1 0 : ℂ)*(z:ℂ)+(g 1 1 : ℂ)
  let G := Matrix.SpecialLinearGroup.toGL g
  have hD : UpperHalfPlane.denom G (z:ℂ)=d := rfl
  have hd : d≠0 := hD ▸ UpperHalfPlane.denom_ne_zero G z
  have hN := (Complex.normSq_pos.mpr hd).ne'
  have he : ((g • z : ℍ):ℂ)=n/d := by
    simpa only [Algebra.algebraMap_self_apply] using UpperHalfPlane.coe_specialLinearGroup_apply g z
  have hdet : (↑(Matrix.GeneralLinearGroup.det G):ℝ)=1 := by
    change Matrix.det g.val=1
    exact g.property
  have hi : (g • z).im=z.im/Complex.normSq d := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq G z
    rw [hdet,abs_one,one_mul,hD] at h
    exact h
  let P : ℂ := (g 1 0 : ℂ)*(z:ℂ)^2+((g 1 1-g 0 0 : ℝ):ℂ)*(z:ℂ)-(g 0 1 : ℂ)
  have hDiff : ((g • z:ℍ):ℂ)-(z:ℂ)=(-P)/d := by
    rw [he]
    apply (eq_div_iff hd).mpr
    rw [sub_mul,div_mul_cancel₀ _ hd]
    dsimp only [n,d,P]
    push_cast
    ring
  rw [UpperHalfPlane.cosh_dist,dist_comm (z:ℂ),dist_eq_norm,Complex.sq_norm,hDiff,
    Complex.normSq_div,Complex.normSq_neg,hi]
  change 1+Complex.normSq P/Complex.normSq d/(2*z.im*(z.im/Complex.normSq d)) =
    1+Complex.normSq P/(2*z.im^2)
  field_simp [hN,z.im_pos.ne']

private theorem cosh_AB_displacement (w : ℝ) (z : ℍ) :
    Real.cosh (dist z ((parabolicA w*parabolicB w) • z)) =
      1+(w^2/2)*(((z.re^2+z.im^2-w*z.re+1)/z.im)^2+(w^2-4)) := by
  rw [cosh_dist_mobius_displacement]
  have h₁ : (parabolicA w*parabolicB w) 1 0=-w := by
    change (!![1,w;0,1]*!![1,0;-w,1] : Matrix (Fin 2) (Fin 2) ℝ) 1 0=_
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have h₂ : (parabolicA w*parabolicB w) 1 1=1 := by
    change (!![1,w;0,1]*!![1,0;-w,1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1=_
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have h₃ : (parabolicA w*parabolicB w) 0 0=1+w*(-w) := by
    change (!![1,w;0,1]*!![1,0;-w,1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0=_
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have h₄ : (parabolicA w*parabolicB w) 0 1=w := by
    change (!![1,w;0,1]*!![1,0;-w,1] : Matrix (Fin 2) (Fin 2) ℝ) 0 1=_
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  rw [h₁,h₂,h₃,h₄]
  push_cast
  rw [show (- (w:ℂ))*(z:ℂ)^2+((1:ℂ)-(1+(w:ℂ)*(-(w:ℂ))))*(z:ℂ)-(w:ℂ)
      =(-(w:ℂ))*((z:ℂ)^2-(w:ℂ)*(z:ℂ)+1) by ring]
  rw [Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_ofReal,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  rw [pow_two (z:ℂ)]
  simp only [Complex.mul_re,Complex.mul_im,zero_mul,sub_zero,add_zero,coe_re,coe_im]
  field_simp [z.im_pos.ne']
  ring

/-- The actual minimum-displacement locus of the paper's product peripheral
is the literal semicircle centred at w/2 with squared radius w²/4−1. -/
theorem actual_AB_axis_semicircle (w : ℝ) (hw : 2<w) :
    axisSet (QuotientGroup.mk (parabolicA w*parabolicB w) : PSL2) =
      {z : ℍ | (z.re-w/2)^2+z.im^2=w^2/4-1} := by
  let A := parabolicA w*parabolicB w
  let r := Real.sqrt (w^2/4-1)
  have hr₀ : 0<w^2/4-1 := by nlinarith
  have hr : 0<r := Real.sqrt_pos.mpr hr₀
  let z₀ : ℍ := ⟨⟨w/2,r⟩,hr⟩
  have hZ : z₀.re^2+z₀.im^2-w*z₀.re+1=0 := by
    change (w/2)^2+r^2-w*(w/2)+1=0
    have h := Real.sq_sqrt hr₀.le
    change r^2=w^2/4-1 at h
    linarith
  have hM : Real.cosh (dist z₀ (A • z₀)) = 1+(w^2/2)*(w^2-4) := by
    rw [cosh_AB_displacement,hZ]
    ring
  have hLeast : IsLeast (range (fun z : ℍ=>dist z (A • z))) (dist z₀ (A • z₀)) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨z,rfl⟩
    have h := mul_nonneg (by positivity : 0≤w^2/2)
      (sq_nonneg ((z.re^2+z.im^2-w*z.re+1)/z.im))
    have he : Real.cosh (dist z₀ (A • z₀))≤Real.cosh (dist z (A • z)) := by
      rw [hM,cosh_AB_displacement]
      linarith
    simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp he
  ext z
  change dist z (A • z)=sInf (range (fun p : ℍ=>dist p (A • p))) ↔
    (z.re-w/2)^2+z.im^2=w^2/4-1
  rw [hLeast.csInf_eq]
  constructor
  · intro h
    have he := congrArg Real.cosh h
    rw [hM,cosh_AB_displacement] at he
    have hz : (w^2/2)*((z.re^2+z.im^2-w*z.re+1)/z.im)^2=0 := by linarith
    have hw₂ : 0<w^2/2 := div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
    have hQsq := (mul_eq_zero.mp hz).resolve_left hw₂.ne'
    rw [pow_two] at hQsq
    have hQ := mul_self_eq_zero.mp hQsq
    have hF := (div_eq_zero_iff.mp hQ).resolve_right z.im_pos.ne'
    nlinarith
  · intro h
    have hz : z.re^2+z.im^2-w*z.re+1=0 := by nlinarith
    apply Real.cosh_injOn dist_nonneg dist_nonneg
    rw [hM,cosh_AB_displacement,hz]
    ring

end WP.V5.Spectral.HeckeIndexTwoProof
