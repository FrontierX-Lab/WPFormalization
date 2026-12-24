import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcArea
import Papers.WP.Proof.Geometry.ParabolicHoroball

/-! The horizontal spine approximation in the original one-period
development follows from the area of its actual upper rectangle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem original_developed_above_constant_area
    (l r h : ℝ) (hh : 0 < h) :
    volume (developedAbove (fun _ => h) (Ioo l r) 0) = ENNReal.ofReal ((r-l)/h) := by
  rw [volume_developedAbove _ _ _ measurable_const measurableSet_Ioo (fun _ _ => hh)]
  simp only [Real.exp_zero,mul_one,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
  rw [←ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1/h)]
  congr 1
  ring

private theorem actual_origin_section_volume
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (P : SL(2,ℝ)) (a : R.cusps.lift.group)
    (ha : a ∈ primitiveParabolics R.cusps.lift.group)
    (hForm : inFrame P a = unipotent 1 ∨ inFrame P a = -unipotent 1) :
    volume (originSectionRegion R.cusps.lift.group P) = ENNReal.ofReal (2*Real.pi*(t.val.1.numLeaves:ℝ)) := by
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  let : IsCancelSMul R.cusps.lift.group ℍ := R.cusps.free
  have hMap := originSectionRegion_map_area R.cusps.lift P a ha hForm
  have hTop := congrArg (fun μ : Measure (OrbitSurface Γ) => μ univ) hMap
  rw [Measure.map_apply (measurable_projection Γ) MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,R.geometry.area_mass,finite_realization_area t.val R] at hTop
  exact hTop

/-- The hyperbolic length of an actual same-height horizontal segment
in the original one-period development is at most the total area. -/
theorem finiteOrigin_horizontal_width_le_actual_area
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (l r h : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (hh : 0 < h) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    (∀ x ∈ Ioo l r, originRedHeight R.cusps.lift.group P x ≤ h) →
      (r-l)/h ≤ 2*Real.pi*(t.val.1.numLeaves:ℝ) := by
  intro R P hBottom
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let S := originSectionRegion Δ P
  let W := developedAbove (fun _ => h) (Ioo l r) 0
  let g (z : ℍ) := P⁻¹ • z
  obtain ⟨a,ha,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hMeasure : MeasurePreserving g volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) volume
  have hW : MeasurableSet W := measurableSet_developedAbove measurable_const measurableSet_Ioo _
  have hInto : g ⁻¹' W ⊆ S := by
    intro z hz
    change (g z).re ∈ Ioo l r ∧ h*Real.exp 0 < (g z).im at hz
    simp only [Real.exp_zero,mul_one] at hz
    have hx : (g z).re ∈ Ico (0:ℝ) 1 := ⟨hl.trans hz.1.1.le,hz.1.2.trans_le hr⟩
    have hAbove := (hBottom (g z).re hz.1).trans_lt hz.2
    have hMem := originSectionRegion_of_above_redHeight Δ P a ha hForm hx hAbove
    simpa only [g,smul_inv_smul] using hMem
  have hS : volume S = ENNReal.ofReal (2*Real.pi*(t.val.1.numLeaves:ℝ)) :=
    actual_origin_section_volume t R P a ha hForm
  have hArea : volume W ≤ volume S := by
    rw [←hMeasure.measure_preimage hW.nullMeasurableSet]
    exact measure_mono hInto
  change volume (developedAbove (fun _ => h) (Ioo l r) 0) ≤ _ at hArea
  rw [original_developed_above_constant_area l r h hh,hS] at hArea
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hArea

private theorem actual_same_height_dist_le_log_width (p q : ℍ) (h : p.im = q.im) :
    dist p q ≤ 2*Real.log (1+|q.re-p.re|/p.im) := by
  have he : (q.re-p.re) +ᵥ p = q := by
    apply UpperHalfPlane.ext_re_im
    · rw [UpperHalfPlane.vadd_re]
      ring
    · rw [UpperHalfPlane.vadd_im,h]
  let a := |q.re-p.re|/(2*p.im)
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) (by positivity)
  have hS : Real.sqrt (1+a^2) ≤ 1+a := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith only [ha],?_⟩
    nlinarith only [ha]
  have hPos : 0 < a+Real.sqrt (1+a^2) := by positivity
  have hl := Real.log_le_log hPos (show a+Real.sqrt (1+a^2) ≤ 1+2*a by linarith only [hS])
  have hEq : 2*a = |q.re-p.re|/p.im := by
    dsimp only [a]
    field_simp [p.im_pos.ne']
  rw [←hEq,←he]
  have hDisp := horizontal_displacement (q.re-p.re) p
  change dist p ((q.re-p.re) +ᵥ p) = 2*Real.arsinh a at hDisp
  rw [hDisp,Real.arsinh]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

/-- The original logarithmic horizontal-distance estimate of Budd–Curien
Proposition 37 on the actual complete one-period development. -/
theorem finiteOrigin_horizontal_dist_le_paper_bound
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (p q : ℍ) (hY : p.im = q.im) (hP : p.re ∈ Icc (0:ℝ) 1) (hQ : q.re ∈ Icc (0:ℝ) 1) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    (∀ x ∈ uIcc p.re q.re, originRedHeight R.cusps.lift.group P x ≤ p.im) →
      dist p q ≤ 2*Real.log (t.val.1.numLeaves:ℝ)+10 := by
  intro R P hGraph
  let l := min p.re q.re
  let r := max p.re q.re
  let N := (t.val.1.numLeaves:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr t.val.1.numLeaves_pos
  have hN₁ : 1 ≤ N := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt t.val.1.numLeaves_pos)
    simpa only [Nat.cast_one] using h
  have hWidth := finiteOrigin_horizontal_width_le_actual_area F t l r p.im
    (le_min hP.1 hQ.1) (max_le hP.2 hQ.2) p.im_pos
    (fun x hx => hGraph x ⟨hx.1.le,hx.2.le⟩)
  have hR : |q.re-p.re| = r-l := by
    dsimp only [r,l]
    rcases le_total p.re q.re with h | h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hLin : 1+|q.re-p.re|/p.im ≤ 9*N := by
    rw [hR]
    have hPi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hN.le
    change (r-l)/p.im ≤ 2*Real.pi*N at hWidth
    linarith only [hWidth,hN₁,hPi]
  have hLog := Real.log_le_log (by positivity : 0 < 1+|q.re-p.re|/p.im) hLin
  rw [Real.log_mul (by norm_num) hN.ne'] at hLog
  have hLogNine : Real.log (9:ℝ) ≤ 4 := by
    rw [show (9:ℝ) = 3*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith only [h]
  have hDist := actual_same_height_dist_le_log_width p q hY
  linarith only [hDist,hLog,hLogNine]

private theorem shifted_unit_cusp_frame (P : SL(2,ℝ)) (s : ℝ) (a : SL(2,ℝ)) :
    inFrame P a = unipotent 1 ∨ inFrame P a = -unipotent 1 →
      inFrame (P*unipotent s) a = unipotent 1 ∨ inFrame (P*unipotent s) a = -unipotent 1 := by
  intro h
  have hM : unipotent 1 * unipotent s = unipotent s * unipotent 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  have hU : (unipotent s)⁻¹*unipotent 1*unipotent s = unipotent 1 := by
    rw [mul_assoc,hM,←mul_assoc,inv_mul_cancel,one_mul]
  have hEq : inFrame (P*unipotent s) a = (unipotent s)⁻¹*inFrame P a*unipotent s := by
    unfold inFrame
    group
  rcases h with he | he
  · exact .inl (by rw [hEq,he,hU])
  · exact .inr (by rw [hEq,he,mul_neg,neg_mul,hU])

private theorem shifted_origin_red_height (Δ : Subgroup SL(2,ℝ)) (P : SL(2,ℝ)) (s x : ℝ) :
    originRedHeight Δ (P*unipotent s) x = originRedHeight Δ P (s+x) := by
  unfold originRedHeight
  congr 1
  apply congrArg range
  funext a
  let A := inFrame P (a:SL(2,ℝ))
  let B := inFrame (P*unipotent s) (a:SL(2,ℝ))
  have hInv : (unipotent s)⁻¹ = unipotent (-s) := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent]
  have hB : B = unipotent (-s) * A * unipotent s := by
    rw [←hInv]
    dsimp only [A,B,inFrame]
    group
  have hc : B 1 0 = A 1 0 := by
    rw [hB]
    change ((unipotent (-s)).val*A.val*(unipotent s).val) 1 0 = _
    simp [unipotent,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  have hd : B 1 1 = A 1 0*s+A 1 1 := by
    rw [hB]
    change ((unipotent (-s)).val*A.val*(unipotent s).val) 1 1 = _
    simp [unipotent,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  change originCircleHeight B x = originCircleHeight A (s+x)
  unfold originCircleHeight
  rw [hc,hd,show A 1 0*x+(A 1 0*s+A 1 1) = A 1 0*(s+x)+A 1 1 by ring]

/-- A horizontal interval of width at most one period is bounded by the
same total area, even when it crosses the distinguished origin cut. -/
theorem finiteOrigin_horizontal_width_le_actual_area_across_cut
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (l r h : ℝ) (hlr : r-l ≤ 1) (hh : 0 < h) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    (∀ x ∈ Ioo l r, originRedHeight R.cusps.lift.group P x ≤ h) →
      (r-l)/h ≤ 2*Real.pi*(t.val.1.numLeaves:ℝ) := by
  intro R P hBottom
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let Q := P*unipotent l
  let S := originSectionRegion Δ Q
  let W := developedAbove (fun _ => h) (Ioo 0 (r-l)) 0
  let g (z : ℍ) := Q⁻¹ • z
  obtain ⟨a,ha,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hQ := shifted_unit_cusp_frame P l (a:SL(2,ℝ)) hForm
  have hMeasure : MeasurePreserving g volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹) volume
  have hW : MeasurableSet W := measurableSet_developedAbove measurable_const measurableSet_Ioo _
  have hInto : g ⁻¹' W ⊆ S := by
    intro z hz
    change (g z).re ∈ Ioo 0 (r-l) ∧ h*Real.exp 0 < (g z).im at hz
    simp only [Real.exp_zero,mul_one] at hz
    have hx : (g z).re ∈ Ico (0:ℝ) 1 := ⟨hz.1.1.le,hz.1.2.trans_le hlr⟩
    have hx' : l+(g z).re ∈ Ioo l r := ⟨by linarith only [hz.1.1],by linarith only [hz.1.2]⟩
    have hAbove : originRedHeight Δ Q (g z).re < (g z).im := by
      rw [shifted_origin_red_height]
      exact (hBottom _ hx').trans_lt hz.2
    have hMem := originSectionRegion_of_above_redHeight Δ Q a ha hQ hx hAbove
    simpa only [g,smul_inv_smul] using hMem
  have hS : volume S = ENNReal.ofReal (2*Real.pi*(t.val.1.numLeaves:ℝ)) :=
    actual_origin_section_volume t R Q a ha hQ
  have hArea : volume W ≤ volume S := by
    rw [←hMeasure.measure_preimage hW.nullMeasurableSet]
    exact measure_mono hInto
  change volume (developedAbove (fun _ => h) (Ioo 0 (r-l)) 0) ≤ _ at hArea
  rw [original_developed_above_constant_area 0 (r-l) h hh,sub_zero,hS] at hArea
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hArea

/-- BC Proposition 37 has the same constant for the complementary
contour segment, which may cross the cut at phase zero. -/
theorem finiteOrigin_horizontal_dist_le_paper_bound_across_cut
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (p q : ℍ) (hY : p.im = q.im) (hWidth : |q.re-p.re| ≤ 1) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    (∀ x ∈ Ioo (min p.re q.re) (max p.re q.re), originRedHeight R.cusps.lift.group P x ≤ p.im) →
      dist p q ≤ 2*Real.log (t.val.1.numLeaves:ℝ)+10 := by
  intro R P hGraph
  let l := min p.re q.re
  let r := max p.re q.re
  let N := (t.val.1.numLeaves:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr t.val.1.numLeaves_pos
  have hN₁ : 1 ≤ N := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt t.val.1.numLeaves_pos)
    simpa only [Nat.cast_one] using h
  have hSpan : |q.re-p.re| = r-l := by
    dsimp only [r,l]
    rcases le_total p.re q.re with h | h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hLength := finiteOrigin_horizontal_width_le_actual_area_across_cut F t l r p.im
    (hSpan ▸ hWidth) p.im_pos hGraph
  have hLin : 1+|q.re-p.re|/p.im ≤ 9*N := by
    rw [hSpan]
    have hPi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hN.le
    change (r-l)/p.im ≤ 2*Real.pi*N at hLength
    linarith only [hLength,hN₁,hPi]
  have hLog := Real.log_le_log (by positivity : 0 < 1+|q.re-p.re|/p.im) hLin
  rw [Real.log_mul (by norm_num) hN.ne'] at hLog
  have hLogNine : Real.log (9:ℝ) ≤ 4 := by
    rw [show (9:ℝ) = 3*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith only [h]
  have hDist := actual_same_height_dist_le_log_width p q hY
  linarith only [hDist,hLog,hLogNine]

end WP.V5.Brownian.BC
