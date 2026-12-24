import Papers.WP.Proof.Geometry.HyperbolicDirichletOrbit
import Papers.WP.Proof.Spectral.Hecke.Group.HeckeActionIdentities
import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup
import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicComplexAction
import Papers.WP.Proof.Spectral.Funnel.PairNormalization.ParabolicPartnerNormalization

/-! Two Hecke-strip copies cover the actual two-parabolic quotient. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open UpperHalfPlane
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.ParabolicPairProof
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups

private theorem inversion_smul_involution (z : ℍ) :
    heckeInversion • (heckeInversion • z)=z := by
  rw [←mul_smul,inversion_square,Axial.neg_smul,one_smul]

private theorem inversion_coe_smul (z : ℍ) : ((heckeInversion • z : ℍ) : ℂ)=-(z:ℂ)⁻¹ := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  unfold heckeInversion
  simp [div_eq_mul_inv]

private theorem cosh_dist_translate_I (a : ℝ) (z : ℍ) :
    Real.cosh (dist z (parabolicA a • UpperHalfPlane.I)) =
      ((z.re-a)^2+z.im^2+1)/(2*z.im) := by
  have hr : (parabolicA a • UpperHalfPlane.I).re=a := by
    change Complex.re ((parabolicA a • UpperHalfPlane.I : ℍ) : ℂ)=a
    rw [parabolicA_coe_smul,coe_I]
    simp
  have hi : (parabolicA a • UpperHalfPlane.I).im=1 := by
    change Complex.im ((parabolicA a • UpperHalfPlane.I : ℍ) : ℂ)=1
    rw [parabolicA_coe_smul,coe_I]
    simp
  rw [UpperHalfPlane.cosh_dist',hr,hi]
  norm_num

private theorem abs_re_le_of_parabolic_dist (w : ℝ) (hw : 0<w) (z : ℍ)
    (h₁ : dist z UpperHalfPlane.I ≤ dist z (parabolicA w • UpperHalfPlane.I))
    (h₂ : dist z UpperHalfPlane.I ≤ dist z ((parabolicA w)⁻¹ • UpperHalfPlane.I)) :
    |z.re|≤w/2 := by
  have hI : UpperHalfPlane.I=parabolicA 0 • UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [parabolicA_coe_smul]
    norm_num
  have hCos₁ : Real.cosh (dist z UpperHalfPlane.I) ≤
      Real.cosh (dist z (parabolicA w • UpperHalfPlane.I)) :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg dist_nonneg] using h₁)
  have hCos₂ : Real.cosh (dist z UpperHalfPlane.I) ≤
      Real.cosh (dist z ((parabolicA w)⁻¹ • UpperHalfPlane.I)) :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg dist_nonneg] using h₂)
  nth_rw 1 [hI] at hCos₁ hCos₂
  rw [cosh_dist_translate_I,cosh_dist_translate_I] at hCos₁
  rw [parabolicA_inv,cosh_dist_translate_I,cosh_dist_translate_I] at hCos₂
  have hDen : 0<2*z.im := by positivity
  have hR := (div_le_div_iff_of_pos_right hDen).mp hCos₁
  have hL := (div_le_div_iff_of_pos_right hDen).mp hCos₂
  exact abs_le.mpr ⟨le_of_not_gt (fun h=>by nlinarith [mul_pos hw (show 0< -w/2-z.re by linarith)]),
    le_of_not_gt (fun h=>by nlinarith [mul_pos hw (show 0<z.re-w/2 by linarith)])⟩

/-- One of the two closed Hecke strips, before the two cusp and funnel
truncations. The other copy is its image under the literal inversion. -/
def closedHeckeStrip (w : ℝ) : Set ℍ :=
  {z | |z.re|≤w/2 ∧ 1≤z.re^2+z.im^2}

/-- The Dirichlet cell at the inversion-fixed point lies in the two literal
Hecke strips at every positive translation parameter. -/
theorem dirichletCell_closedHeckeStrip_or_inversion (w : ℝ) (hw : 0 < w)
    (z : ℍ) (hz : z ∈ dirichletCell (twoParabolicSLGroup w) UpperHalfPlane.I) :
    z ∈ closedHeckeStrip w ∨ heckeInversion • z ∈ closedHeckeStrip w := by
  let Γ := twoParabolicSLGroup w
  let a : Γ := ⟨parabolicA w,Subgroup.subset_closure (Or.inl rfl)⟩
  let b : Γ := ⟨parabolicB w,Subgroup.subset_closure (Or.inr rfl)⟩
  have hx : |z.re|≤w/2 := abs_re_le_of_parabolic_dist w hw z (hz a) (hz a⁻¹)
  have hInvI : heckeInversion⁻¹ • UpperHalfPlane.I=UpperHalfPlane.I := by
    simpa only [inversion_fixes_I] using inv_smul_smul heckeInversion UpperHalfPlane.I
  have hSI (m : SL(2,ℝ)) :
      heckeInversion • ((heckeInversion*m*heckeInversion⁻¹) • UpperHalfPlane.I)=
        m • UpperHalfPlane.I := by
    simp only [mul_smul,hInvI,inversion_smul_involution]
  have hB : heckeInversion • ((b:SL(2,ℝ)) • UpperHalfPlane.I)=
      parabolicA w • UpperHalfPlane.I := by
    change heckeInversion • (parabolicB w • UpperHalfPlane.I)=_
    rw [←inversion_conjugate_A,hSI]
  have hB' : heckeInversion • (((b:SL(2,ℝ))⁻¹) • UpperHalfPlane.I)=
      (parabolicA w)⁻¹ • UpperHalfPlane.I := by
    change heckeInversion • ((parabolicB w)⁻¹ • UpperHalfPlane.I)=_
    rw [←inversion_conjugate_A,show (heckeInversion*parabolicA w*heckeInversion⁻¹)⁻¹=
      heckeInversion*(parabolicA w)⁻¹*heckeInversion⁻¹ by group,hSI]
  have hFirst : dist z UpperHalfPlane.I ≤ dist z ((b:SL(2,ℝ)) • UpperHalfPlane.I) := hz b
  have hSecond : dist z UpperHalfPlane.I ≤ dist z (((b:SL(2,ℝ))⁻¹) • UpperHalfPlane.I) := hz b⁻¹
  have hIso := (isometry_smul ℍ heckeInversion).dist_eq
  have hSx : |(heckeInversion • z).re|≤w/2 := by
    apply abs_re_le_of_parabolic_dist w hw
    · have he : dist (heckeInversion • z) (heckeInversion • UpperHalfPlane.I) ≤
          dist (heckeInversion • z) (heckeInversion • ((b:SL(2,ℝ)) • UpperHalfPlane.I)) := by
        simpa only [hIso] using hFirst
      simpa only [inversion_fixes_I,hB] using he
    · have he : dist (heckeInversion • z) (heckeInversion • UpperHalfPlane.I) ≤
          dist (heckeInversion • z) (heckeInversion • (((b:SL(2,ℝ))⁻¹) • UpperHalfPlane.I)) := by
        simpa only [hIso] using hSecond
      simpa only [inversion_fixes_I,hB'] using he
  by_cases h : 1 ≤ z.re^2 + z.im^2
  · exact Or.inl ⟨hx,h⟩
  · refine Or.inr ⟨hSx,?_⟩
    have hNorm (u : ℍ) : ‖(u:ℂ)‖^2=u.re^2+u.im^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change u.re*u.re+u.im*u.im=u.re^2+u.im^2
      ring
    have hN : ‖(z:ℂ)‖≤1 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      rw [hNorm]
      norm_num
      exact le_of_lt (lt_of_not_ge h)
    have hZ : 0<‖(z:ℂ)‖ := norm_pos_iff.mpr z.ne_zero
    rw [←hNorm,inversion_coe_smul,norm_neg,norm_inv]
    have h' : 1≤‖(z:ℂ)‖⁻¹ := by
      rw [le_inv_comm₀ (by norm_num : 0<(1:ℝ)) hZ,inv_one]
      exact hN
    simpa using pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) h' 2

/-- Every point of the actual two-parabolic quotient has a representative
in one of the two closed Hecke strips, proved by the nearest orbit lift
and the two actual parabolic translations. -/
theorem projection_closedHeckeStrip_two_copies (w : ℝ) (hw : 2<w)
    (p : OrbitSurface (twoParabolicSLGroup w)) :
    ∃ z ∈ closedHeckeStrip w,
      OrbitSurface.projection (twoParabolicSLGroup w) z=p ∨
      OrbitSurface.projection (twoParabolicSLGroup w) (heckeInversion • z)=p := by
  let Γ := twoParabolicSLGroup w
  let _ := twoParabolicSLGroup_discrete w hw
  obtain ⟨z,hz,hproj⟩ := projection_dirichletCell_surjective Γ UpperHalfPlane.I p
  rcases dirichletCell_closedHeckeStrip_or_inversion w (by linarith) z hz with h | h
  · exact ⟨z,h,Or.inl hproj⟩
  · refine ⟨heckeInversion • z,h,Or.inr ?_⟩
    rwa [inversion_smul_involution]

end WP.V5.Spectral.HeckeIndexTwoProof
