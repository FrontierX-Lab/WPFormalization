import Papers.WP.Proof.Geometry.CuspOpeningBMZRibFrame
import Papers.WP.Proof.Geometry.CuspOpeningLeafClosure
import Papers.WP.Proof.Geometry.CuspOpeningLeafAngle

/-! The signed regions between the three original BMZ degree-one ribs
in the same normalized leaf chart as the O.2 cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

/-- The signed disk inequality of an actual upper semicircular rib. -/
def bmzRibSide (center radius : ℝ) (z : ℍ) : ℝ :=
  (z.re-center)^2+z.im^2-radius^2

private theorem bmz_sub_one_ne_zero (z : ℍ) : (z : ℂ)-1 ≠ 0 := by
  intro h
  exact z.im_ne_zero (by simpa using congrArg Complex.im h)

private theorem bmz_rib_frame_coe (q : ℝ) (hq : 1 < q) (z : ℍ) :
    ((bmzRibFrame q hq • z : ℍ) : ℂ) =
      (-(z:ℂ) + (1-2*(q:ℂ))) / ((z:ℂ)-1) / ((q:ℂ)-1) := by
  let s := Real.sqrt (2*q*(q-1))
  have hs : 0 < s := by dsimp [s]; positivity
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hqC : (q:ℂ)-1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hq.ne')
  have hz := bmz_sub_one_ne_zero z
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change ((((-1/s:ℝ):ℂ)*(z:ℂ)+(((1-2*q)/s:ℝ):ℂ)) /
      (((((q-1)/s:ℝ):ℂ))*(z:ℂ)+(((1-q)/s:ℝ):ℂ))) = _
  push_cast
  have hDen : (((q:ℂ)-1)/(s:ℂ))*(z:ℂ)+(1-(q:ℂ))/(s:ℂ) =
      ((q:ℂ)-1)*((z:ℂ)-1)/(s:ℂ) := by field_simp [hsC]; ring
  rw [hDen]
  field_simp [hsC,hqC,hz]

private theorem bmz_rib_generator_coordinates (q : ℝ) (hq : 1 < q) (z : ℍ) :
    (bmzRibGenerator q hq • z).re = q^2*z.re+(q-1)^2 ∧
    (bmzRibGenerator q hq • z).im = q^2*z.im := by
  have hq₀ : q ≠ 0 := by linarith
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq₀
  have hf : ((bmzRibGenerator q hq • z : ℍ):ℂ) =
      (q:ℂ)^2*(z:ℂ)+((q:ℂ)-1)^2 := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [bmzRibGenerator]
    field_simp [hqC]
  have hRe := congrArg Complex.re hf
  have hIm := congrArg Complex.im hf
  simp only [pow_two,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.one_re,
    Complex.one_im, Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.add_im,zero_mul,
    mul_zero,sub_zero,add_zero,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im] at hRe hIm
  exact ⟨by linarith only [hRe],by linarith only [hIm]⟩

private theorem bmz_rib_frame_real_coordinate (q : ℝ) (hq : 1 < q) (z : ℍ) :
    (bmzRibFrame q hq • z).re =
      -bmzRibSide (1-q) q z / ((q-1)*((z.re-1)^2+z.im^2)) := by
  rw [←UpperHalfPlane.coe_re,bmz_rib_frame_coe]
  have hq₀ : q-1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hD : (z.re-1)^2+z.im^2 ≠ 0 := by positivity
  rw [show (q:ℂ)-1 = ((q-1:ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re,Complex.div_re]
  simp only [Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero,add_zero,
    Complex.normSq_apply,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  unfold bmzRibSide
  field_simp [hq₀,hD]
  ring

private theorem bmz_rib_frame_real_signs (q : ℝ) (hq : 1 < q) (z : ℍ) :
    ((bmzRibFrame q hq • z).re ≤ 1 ↔ 0 ≤ bmzRibSide 0 1 z) ∧
    (0 ≤ (bmzRibFrame q hq • z).re ↔ bmzRibSide (1-q) q z ≤ 0) := by
  have hD : 0 < (q-1)*((z.re-1)^2+z.im^2) := by
    have : 0 < q-1 := sub_pos.mpr hq
    positivity
  rw [bmz_rib_frame_real_coordinate q hq z]
  constructor
  · rw [div_le_iff₀ hD,one_mul,←sub_nonneg]
    rw [show (q-1)*((z.re-1)^2+z.im^2)-(-bmzRibSide (1-q) q z) =
      q*bmzRibSide 0 1 z by unfold bmzRibSide; ring]
    exact mul_nonneg_iff_of_pos_left (by linarith)
  · rw [le_div_iff₀ hD,zero_mul,neg_nonneg]

theorem opening_relative_denominator_positive (d : ℝ) (z : ℍ) :
    0 < Complex.normSq ((d:ℂ)*(z:ℂ)+1) := by
  apply Complex.normSq_pos.mpr
  intro h
  by_cases hd : d=0
  · simp [hd] at h
  · have hi : d*z.im=0 := by
      simpa [Complex.mul_im,UpperHalfPlane.coe_im] using congrArg Complex.im h
    exact (mul_ne_zero hd z.im_ne_zero) hi

/-- The opened pairing carries distance from the old origin at zero
to distance from its representative at one through its Möbius denominator. -/
theorem opening_matrix_complex_sub_one (d : ℝ) (z : ℍ) :
    ((openingMatrix d • z : ℍ):ℂ)-1 = (z:ℂ)/((d:ℂ)*(z:ℂ)+1) := by
  let C : ℂ := (d:ℂ)*(z:ℂ)+1
  have hC : C ≠ 0 := Complex.normSq_pos.mp (opening_relative_denominator_positive d z)
  rw [openingMatrix_smul_coe]
  unfold openingMobius
  change ((((1+d:ℝ):ℂ)*(z:ℂ)+1)/C)-1 = (z:ℂ)/C
  push_cast
  field_simp [hC]
  unfold C
  ring

/-- The signed side separation of the literal opening Möbius action. -/
theorem opening_matrix_relative_real (d : ℝ) (z : ℍ) :
    (openingMatrix d • z).re-1 =
      (d*(z.re^2+z.im^2)+z.re) / Complex.normSq ((d:ℂ)*(z:ℂ)+1) := by
  let C : ℂ := (d:ℂ)*(z:ℂ)+1
  have hSub := opening_matrix_complex_sub_one d z
  change ((openingMatrix d • z : ℍ):ℂ)-1 = (z:ℂ)/C at hSub
  have hCr : C.re = d*z.re+1 := by simp [C,Complex.mul_re]
  have hCi : C.im = d*z.im := by simp [C,Complex.mul_im]
  have hRe := congrArg Complex.re hSub
  rw [Complex.sub_re,Complex.one_re,UpperHalfPlane.coe_re,Complex.div_re,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,hCr,hCi,←add_div] at hRe
  rw [hRe]
  congr 1
  ring

private theorem opening_matrix_real_right_side (d : ℝ) (z : ℍ) :
    1 ≤ (openingMatrix d • z).re ↔ 0 ≤ d*(z.re^2+z.im^2)+z.re := by
  rw [←sub_nonneg,opening_matrix_relative_real,
    le_div_iff₀ (opening_relative_denominator_positive d z),zero_mul]

/-- The positive target side pairing sends the inward side of the
replacement circle into the outward side of the original right rail. -/
theorem opening_matrix_strict_right_side (d : ℝ) (z : ℍ) :
    1 < (openingMatrix d • z).re ↔ 0 < d*(z.re^2+z.im^2)+z.re := by
  rw [←sub_pos,opening_matrix_relative_real,
    lt_div_iff₀ (opening_relative_denominator_positive d z),zero_mul]

/-- The inverse transports the left side of the right rail to the
exterior of the circular target side, with the same actual side pairing. -/
theorem opening_matrix_strict_left_side (d : ℝ) (z : ℍ) :
    (openingMatrix d • z).re < 1 ↔ d*(z.re^2+z.im^2)+z.re < 0 := by
  exact not_le.symm.trans ((not_congr (opening_matrix_real_right_side d z)).trans not_le)

private theorem bmz_mul_nonpos_iff {m x : ℝ} (hm : 0 < m) : m*x ≤ 0 ↔ x ≤ 0 := by
  simpa only [mul_zero] using (mul_le_mul_iff_right₀ (b:=x) (c:=0) hm)

private theorem bmz_third_rib_side (q : ℝ) (hq : 1 < q) (z : ℍ) :
    bmzRibSide ((q-1)^2) (q^2) z ≤ 0 ↔
      1 ≤ (openingMatrix (q+q⁻¹-2) • (bmzRibFrame q hq • z)).re := by
  let w := (bmzRibGenerator q hq)⁻¹ • z
  have hw : bmzRibGenerator q hq • w = z := smul_inv_smul _ _
  obtain ⟨hRe,hIm⟩ := bmz_rib_generator_coordinates q hq w
  rw [hw] at hRe hIm
  have hSide : bmzRibSide ((q-1)^2) (q^2) z = q^4*bmzRibSide 0 1 w := by
    unfold bmzRibSide
    rw [hRe,hIm]
    ring
  have hFrame :
      openingMatrix (q+q⁻¹-2) • (bmzRibFrame q hq • z) = bmzRibFrame q hq • w := by
    rw [←bmz_rib_generator_conjugates_to_openingMatrix q hq]
    simp only [mul_smul,inv_smul_smul,w]
  have hqP : 0 < q := by linarith
  rw [hSide,hFrame,bmz_mul_nonpos_iff (pow_pos hqP 4)]
  have hEq : (bmzRibFrame q hq • w).re - 1 =
      -(q*bmzRibSide 0 1 w)/((q-1)*((w.re-1)^2+w.im^2)) := by
    rw [bmz_rib_frame_real_coordinate q hq w]
    have hD : (w.re-1)^2+w.im^2 ≠ 0 := by positivity
    field_simp [sub_ne_zero.mpr hq.ne',hD]
    unfold bmzRibSide
    ring
  have hD : 0 < (q-1)*((w.re-1)^2+w.im^2) := by
    have : 0 < q-1 := sub_pos.mpr hq
    positivity
  symm
  calc
    _ ↔ 0 ≤ (bmzRibFrame q hq • w).re-1 := sub_nonneg.symm
    _ ↔ _ := by
      rw [hEq,le_div_iff₀ hD,zero_mul,neg_nonneg,bmz_mul_nonpos_iff (by linarith : 0 < q)]

/-- The exact degree-one BMZ quadrilateral rib sector goes to the same
closed strip as the old leaf. The two signs specify both sides of the
physical ribs, including the seams. -/
theorem bmz_leaf_quadrilateral_between_original_ribs (q : ℝ) (hq : 1 < q) (z : ℍ) :
    (bmzRibFrame q hq • z).re ∈ Icc (0 : ℝ) 1 ↔
      0 ≤ bmzRibSide 0 1 z ∧ bmzRibSide (1-q) q z ≤ 0 := by
  have h := bmz_rib_frame_real_signs q hq z
  rw [mem_Icc,h.1,h.2,and_comm]

/-- The true degree-one BMZ wedge lies between the second and third
circle ribs. It is identified on the whole upper-half plane, with the
same signed left-rib polynomial that supplies the physical clipping. -/
theorem bmz_leaf_wedge_between_original_ribs (q : ℝ) (hq : 1 < q) (z : ℍ) :
    let w := bmzRibFrame q hq • z
    (w.re ≤ 0 ∧ 0 ≤ (q+q⁻¹-2)*(w.re^2+w.im^2)+w.re) ↔
      0 ≤ bmzRibSide (1-q) q z ∧ bmzRibSide ((q-1)^2) (q^2) z ≤ 0 := by
  intro w
  have hD : 0 < (q-1)*((z.re-1)^2+z.im^2) := by
    have : 0 < q-1 := sub_pos.mpr hq
    positivity
  have hLeft : w.re ≤ 0 ↔ 0 ≤ bmzRibSide (1-q) q z := by
    dsimp only [w]
    rw [bmz_rib_frame_real_coordinate q hq z,div_le_iff₀ hD,zero_mul,neg_nonpos]
  rw [hLeft,←opening_matrix_real_right_side,←bmz_third_rib_side q hq z]

private theorem bmz_strength_positive (q : ℝ) (hq : 1 < q) :
    0 < q+q⁻¹-2 := by
  have hq₀ : 0 < q := by linarith
  have h : q+q⁻¹-2 = (q-1)^2/q := by field_simp [hq₀.ne']; ring
  rw [h]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hq)) hq₀

/-- The core side of the opened boundary axis is the half-plane to the
left of the affine rib generator's vertical axis. In the physical
leaf frame it is exactly the disk used to clip the wedge. -/
theorem bmz_leaf_core_side_in_frame (q : ℝ) (hq : 1 < q) (z : ℍ) :
    let w := bmzRibFrame q hq • z
    let d := q+q⁻¹-2
    (w.re-1/2)^2+w.im^2 ≤ openingAxisRadius d^2 ↔ z.re ≤ -(q-1)/(q+1) := by
  intro w d
  let R := (q+1)/(2*(q-1))
  have hqP : 0 < q := by linarith
  have hqM : 0 < q-1 := sub_pos.mpr hq
  have hqS : 0 < q+1 := by positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hqC : (q:ℂ)-1 ≠ 0 := by exact_mod_cast hqM.ne'
  have hz := bmz_sub_one_ne_zero z
  have hD : d = (q-1)^2/q := by dsimp [d]; field_simp [hqP.ne']; ring
  have hR2 : openingAxisRadius d^2 = R^2 := by
    rw [openingAxisRadius_sq (d:=d) (bmz_strength_positive q hq),hD]
    dsimp [R]
    field_simp [hqP.ne',hqM.ne']
    ring
  have hSub : (w:ℂ)-((1/2:ℝ):ℂ) = (-(R:ℂ)*(z:ℂ)-((R+1:ℝ):ℂ))/((z:ℂ)-1) := by
    dsimp only [w]
    rw [bmz_rib_frame_coe]
    dsimp [R]
    push_cast
    field_simp [hqC,hz]
    ring
  have hZ : 0 < (z.re-1)^2+z.im^2 := by positivity
  have hN : (w.re-1/2)^2+w.im^2 =
      ((R*z.re+(R+1))^2+(R*z.im)^2)/((z.re-1)^2+z.im^2) := by
    have hNorm : (w.re-1/2)^2+w.im^2 = Complex.normSq ((w:ℂ)-((1/2:ℝ):ℂ)) := by
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,pow_two]
    rw [hNorm,hSub,Complex.normSq_div]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
      Complex.one_im,sub_zero,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    congr 1 <;> ring
  rw [hN,hR2,div_le_iff₀ hZ,←sub_nonpos]
  rw [show (R*z.re+(R+1))^2+(R*z.im)^2-R^2*((z.re-1)^2+z.im^2) =
    (2*R+1)*(2*R*z.re+1) by ring]
  rw [bmz_mul_nonpos_iff (by positivity : 0 < 2*R+1)]
  have hC : 2*R*(-(q-1)/(q+1)) = -1 := by dsimp [R]; field_simp [hqS.ne',hqM.ne']
  constructor
  · intro h
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*R)).mp
    rw [hC]
    linarith
  · intro h
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*R)
    rw [hC] at h'
    linarith

/-- The canonical physical clipping of the original BMZ wedge.
The whole closed wedge, with its own two ribs and clipped waist, is
identified by the same frame that normalizes the boundary generator. -/
theorem bmz_leaf_closed_core_wedge_in_frame (q : ℝ) (hq : 1 < q)
    (hDR : (q+q⁻¹-2)*openingAxisRadius (q+q⁻¹-2) ≤ 1/4) (z : ℍ) :
    let w := bmzRibFrame q hq • z
    let d := q+q⁻¹-2
    (w.re,w.im) ∈ openingClosedRetainedWedge d ↔
      0 ≤ bmzRibSide (1-q) q z ∧ bmzRibSide ((q-1)^2) (q^2) z ≤ 0 ∧
        z.re ≤ -(q-1)/(q+1) := by
  intro w d
  have hW : (w.re,w.im) ∈ openingClosedRetainedWedge d ↔
      w.re ≤ 0 ∧ 0 ≤ d*(w.re^2+w.im^2)+w.re ∧ (w.re-1/2)^2+w.im^2 ≤ openingAxisRadius d^2 :=
    Set.ext_iff.mp (closed_opening_wedge_eq_physical_axis_clip (bmz_strength_positive q hq) hDR) w
  have hSector : (w.re ≤ 0 ∧ 0 ≤ d*(w.re^2+w.im^2)+w.re) ↔
      (0 ≤ bmzRibSide (1-q) q z ∧ bmzRibSide ((q-1)^2) (q^2) z ≤ 0) :=
    bmz_leaf_wedge_between_original_ribs q hq z
  rw [hW,←and_assoc]
  exact (and_congr hSector (bmz_leaf_core_side_in_frame q hq z)).trans and_assoc


/-- At the original cutoff scale no lower side of the normalized
quadrilateral is cut by the positive physical boundary. -/
theorem bmz_normalized_leaf_lower_arcs_inside_core {d h : ℝ} (hd : 0 < d) (hh : 0 ≤ h)
    (hGap : normalizedLeafHeight h < openingRibHeight d) (z : ℍ)
    (hz : (z:ℂ) ∈ lowerLeafArc h ∪ lowerLeafArcRight h) :
    z.re ∈ Icc (0 : ℝ) 1 ∧ (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2 := by
  have hX (v : ℂ) (hv : v ∈ lowerLeafArc h ∪ lowerLeafArcRight h) : v.re ∈ Icc (0:ℝ) 1 := by
    rcases hv with hLeft | ⟨w,hRight,rfl⟩
    · exact ⟨hLeft.1.1,hLeft.1.2.trans (by norm_num)⟩
    · change 1-w.re ∈ Icc (0:ℝ) 1
      exact ⟨by linarith only [hRight.1.2],by linarith only [hRight.1.1]⟩
  have hx : z.re ∈ Icc (0:ℝ) 1 := hX _ hz
  have hy : z.im ≤ normalizedLeafHeight h :=
    (normalized_leaf_height_isGreatest hh).2 ⟨(z:ℂ),hz,rfl⟩
  have hSq : z.im^2 ≤ openingRibHeight d^2 :=
    (sq_le_sq₀ z.im_pos.le (openingRibHeight_pos hd).le).mpr (hy.trans hGap.le)
  have hY : z.im^2 < 1/d := by
    rw [openingRibHeight_sq hd] at hSq
    have hden : d < d*(1+d)^2 := by
      apply lt_mul_of_one_lt_right hd
      have h1 : (1:ℝ) < 1+d := by linarith
      simpa only [one_pow] using (sq_lt_sq₀ (by norm_num) (by positivity)).mpr h1
    exact hSq.trans_lt (one_div_lt_one_div_of_lt hd hden)
  have hAbs : |z.re-1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hX2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hAbs
  rw [sq_abs,show (1/2:ℝ)^2 = 1/4 by norm_num] at hX2
  rw [openingAxisRadius_sq hd]
  exact ⟨hx,add_lt_add_of_le_of_lt hX2 hY⟩

end WP.V5.CuspOpening
