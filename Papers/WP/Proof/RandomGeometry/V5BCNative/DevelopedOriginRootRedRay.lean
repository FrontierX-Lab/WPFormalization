import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginPhysicalDualSpine
import Papers.WP.Proof.Geometry.KleinVerticalSideTails

/-! Actual red leaf occurrences have one finite endpoint and one ideal
endpoint, with their exact half-open abscissa window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.RetainedSides

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem klein_re_div_one_sub_im (z : ℍ) :
    (klein z).re/(1-(klein z).im) = z.re :=
  congrArg Complex.re (inverseKlein_klein z)

private theorem ideal_one_sub_im_pos (q : ℂ) (hq : ‖q‖ = 1) (hI : q ≠ Complex.I) :
    0 < 1-q.im := by
  apply sub_pos.mpr
  have h := (Complex.im_le_norm q).trans (le_of_eq hq)
  refine lt_of_le_of_ne h (fun he => hI (Complex.ext ?_ he))
  have hsq := congrArg (fun r : ℝ => r^2) hq
  rw [Complex.sq_norm,Complex.normSq_apply,he] at hsq
  change q.re = 0
  nlinarith only [hsq]

private theorem finite_ideal_combo_in_ball (z : ℍ) (q : ℂ) (hq : ‖q‖ = 1)
    (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (he : s+t=1) :
    s • klein z+t • q ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.le,Real.norm_of_nonneg ht,hq,mul_one]
  calc
    s*‖klein z‖+t < s*1+t := by linarith only [mul_lt_mul_of_pos_left (klein_norm_lt_one z) hs]
    _ = 1 := by rw [mul_one,he]

private theorem finite_ideal_combo_abscissa (z : ℍ) (q : ℂ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 ≤ t) (he : s+t = 1) (hq : 0 < 1-q.im) :
    let D := 1-(klein z).im
    let E := 1-q.im
    let U := s • klein z+t • q
    U.re/(1-U.im) = (s*D*z.re+t*E*(q.re/E))/(s*D+t*E) := by
  intro D E U
  have hD : 0 < D := sub_pos.mpr ((Complex.im_le_norm _).trans_lt (klein_norm_lt_one z))
  have hC : 0 < s*D+t*E := add_pos_of_pos_of_nonneg (mul_pos hs hD) (mul_nonneg ht hq.le)
  have hOne : 1-U.im = s*D+t*E := by
    simp only [U,D,E,Complex.add_im,Complex.smul_im,smul_eq_mul]
    linear_combination -he
  have hX : (klein z).re = D*z.re := by
    rw [mul_comm D]
    exact (div_eq_iff hD.ne').mp (klein_re_div_one_sub_im z)
  have hY : q.re = E*(q.re/E) := by
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
  rw [hOne]
  congr 1
  simp only [U,Complex.add_re,Complex.smul_re,smul_eq_mul]
  rw [hX]
  have hY' : t*q.re = t*E*(q.re/E) := by rw [mul_assoc,←hY]
  rw [hY']
  ring

/-- The true physical abscissas on a Klein geodesic to a finite ideal
point form its half-open affine interval. -/
theorem finiteOrigin_finite_ideal_chord_abscissas (z : ℍ) (q : ℂ)
    (hq : ‖q‖ = 1) (hQI : q ≠ Complex.I) :
    UpperHalfPlane.re '' (klein ⁻¹' segment ℝ (klein z) q) =
      {x | ∃ θ ∈ Ico (0:ℝ) 1, x = (1-θ)*z.re+θ*(q.re/(1-q.im))} := by
  let D := 1-(klein z).im
  let E := 1-q.im
  let r := q.re/E
  have hD : 0 < D := sub_pos.mpr ((Complex.im_le_norm _).trans_lt (klein_norm_lt_one z))
  have hE : 0 < E := ideal_one_sub_im_pos q hq hQI
  ext x
  constructor
  · rintro ⟨w,⟨s,t,hs,ht,hst,hW⟩,rfl⟩
    have hs' : 0 < s := by
      apply lt_of_le_of_ne hs
      intro h
      have hT : t = 1 := by linarith only [hst,h]
      rw [←h,hT,zero_smul,one_smul,zero_add] at hW
      exact (klein_norm_lt_one w).not_ge (by rw [←hW,hq])
    let C := s*D+t*E
    have hC : 0 < C := add_pos_of_pos_of_nonneg (mul_pos hs' hD) (mul_nonneg ht hE.le)
    let θ := t*E/C
    refine ⟨θ,⟨div_nonneg (mul_nonneg ht hE.le) hC.le,?_⟩,?_⟩
    · exact (div_lt_one hC).mpr (lt_add_of_pos_left _ (mul_pos hs' hD))
    have hR := finite_ideal_combo_abscissa z q s t hs' ht hst hE
    change (s • klein z+t • q).re/(1-(s • klein z+t • q).im) = (s*D*z.re+t*E*r)/C at hR
    rw [hW,klein_re_div_one_sub_im] at hR
    rw [hR]
    dsimp only [θ]
    field_simp [hC.ne']
    dsimp only [C]
    ring
  · rintro ⟨θ,hθ,rfl⟩
    let C := (1-θ)/D+θ/E
    have hC : 0 < C := add_pos_of_pos_of_nonneg
      (div_pos (sub_pos.mpr hθ.2) hD) (div_nonneg hθ.1 hE.le)
    let s := ((1-θ)/D)/C
    let t := (θ/E)/C
    have hs : 0 < s := div_pos (div_pos (sub_pos.mpr hθ.2) hD) hC
    have ht : 0 ≤ t := div_nonneg (div_nonneg hθ.1 hE.le) hC.le
    have he : s+t=1 := (add_div _ _ _).symm.trans (div_self hC.ne')
    let U := s • klein z+t • q
    have hU : U ∈ ball (0:ℂ) 1 := finite_ideal_combo_in_ball z q hq s t hs ht he
    let w := kleinHomeomorph.symm ⟨U,hU⟩
    have hw : klein w = U := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨U,hU⟩)
    refine ⟨w,⟨s,t,hs.le,ht,he,hw.symm⟩,?_⟩
    rw [←klein_re_div_one_sub_im w,hw]
    have hR := finite_ideal_combo_abscissa z q s t hs ht he hE
    change U.re/(1-U.im) = (s*D*z.re+t*E*r)/(s*D+t*E) at hR
    rw [hR]
    have hsD : s*D = (1-θ)/C := by dsimp only [s]; field_simp [hD.ne',hC.ne']
    have htE : t*E = θ/C := by dsimp only [t]; field_simp [hE.ne',hC.ne']
    rw [hsD,htE,←add_div,sub_add_cancel]
    field_simp [hC.ne']
    simp only [r,E,mul_div_assoc]

/-- A finite red ray cannot have the origin as its ideal endpoint, and its
other ideal endpoint has a different abscissa from the finite endpoint. -/
theorem finiteOrigin_root_red_ray_ideal_abscissa (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (z : ℍ) (q : ℂ) (hq : ‖q‖ = 1)
    (hRed : ∀ w : ℍ, klein w ∈ segment ℝ (klein z) q →
      w ∈ frontier (originHeightCell R.cusps.lift.group (finiteOriginUnitFrame t R))) :
    q ≠ Complex.I ∧ z.re ≠ q.re/(1-q.im) := by
  let Δ := R.cusps.lift.group
  let P := finiteOriginUnitFrame t R
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hInjective : InjOn UpperHalfPlane.re (klein ⁻¹' segment ℝ (klein z) q) := by
    intro u hu w hw he
    have h := hRed u hu
    have h' := hRed w hw
    rw [frontier_originHeightCell_eq_red_graph Δ P p hp hForm] at h h'
    exact UpperHalfPlane.ext (Complex.ext he (h.trans ((congrArg (originRedHeight Δ P) he).trans h'.symm)))
  have hz : z ∈ klein ⁻¹' segment ℝ (klein z) q := left_mem_segment ℝ _ _
  have hMid : (1/2:ℝ) • klein z+(1/2:ℝ) • q ∈ ball (0:ℂ) 1 :=
    finite_ideal_combo_in_ball z q hq _ _ (by norm_num) (by norm_num) (by norm_num)
  let w := kleinHomeomorph.symm ⟨_,hMid⟩
  have hw : klein w = (1/2:ℝ) • klein z+(1/2:ℝ) • q :=
    congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨_,hMid⟩)
  have hwS : w ∈ klein ⁻¹' segment ℝ (klein z) q :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,hw.symm⟩
  have hNe : w ≠ z := by
    intro he
    rw [he] at hw
    have hQ : klein z = q := by
      apply Complex.ext
      · have hh := congrArg Complex.re hw
        simp only [Complex.add_re,Complex.smul_re,smul_eq_mul] at hh
        linarith only [hh]
      · have hh := congrArg Complex.im hw
        simp only [Complex.add_im,Complex.smul_im,smul_eq_mul] at hh
        linarith only [hh]
    exact (klein_norm_lt_one z).ne (hQ ▸ hq)
  have hI : q ≠ Complex.I := by
    intro he
    have hw' : klein w ∈ segment ℝ (klein z) Complex.I := he ▸ hwS
    exact hNe (hInjective hwS hz ((klein_vertical_tail_iff z w).mp hw').1)
  refine ⟨hI,fun he => hNe (hInjective hwS hz ?_)⟩
  have hW : w.re ∈ UpperHalfPlane.re '' (klein ⁻¹' segment ℝ (klein z) q) := ⟨w,hwS,rfl⟩
  rw [finiteOrigin_finite_ideal_chord_abscissas z q hq hI] at hW
  obtain ⟨θ,_,hθ⟩ := hW
  rw [←he] at hθ
  linarith only [hθ]

end WP.V5.Brownian.BC
