import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPStandardKleinHull
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Transition
import Papers.WP.Proof.Geometry.KleinClosedDiskGroupAction
import Papers.WP.Proof.Geometry.CollarEndpointMatrix
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

/-! Arclength shifts on the actual compact Klein sides, including their ideal endpoints. -/

noncomputable section

open Set Metric Matrix
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry SideDevelopment

private def sideTranslationSL (j : Fin 3) (t : ℝ) : SL(2,ℝ) :=
  sideFrameSL j * diagonal (-t) * (sideFrameSL j)⁻¹

/-- The true projective map whose physical side coordinate changes by the given arclength. -/
def actualFiniteWPKleinSideTranslation (j : Fin 3) (t : ℝ) (q : ℂ) : ℂ :=
  kleinAction (SpecialLinearGroup.mapGL ℝ (sideTranslationSL j t)) q

local notation "Shift" => actualFiniteWPKleinSideTranslation
local notation "Side" => actualFiniteWPStandardKleinSide
local notation "Disk" => closedBall (0 : ℂ) 1

private theorem side_frame_corner (j i : Fin 3) :
    kleinAction (SpecialLinearGroup.mapGL ℝ (sideFrameSL j)) (triangleKleinCorner i) =
      triangleKleinCorner (j + (i + 1)) := by
  have hg (S : SL(2,ℝ)) (a b : Fin 2) : SpecialLinearGroup.mapGL ℝ S a b = S a b := rfl
  simp only [kleinAction,fractionalAffine,kleinActionNumer,kleinActionDenom,hg]
  apply Complex.ext <;>
    fin_cases j <;> fin_cases i <;>
    norm_num [sideFrameSL,triangleKleinCorner,Fin.add_def]

private theorem diagonal_fixes_vertical_ideal (t : ℝ) :
    let h := kleinAction (SpecialLinearGroup.mapGL ℝ (diagonal t))
    h (-Complex.I) = -Complex.I ∧ h Complex.I = Complex.I := by
  intro h
  let g := SpecialLinearGroup.mapGL ℝ (diagonal t)
  let a := Real.exp (t / 2)
  have h00 : g 0 0 = a := rfl
  have h01 : g 0 1 = 0 := rfl
  have h10 : g 1 0 = 0 := rfl
  have h11 : g 1 1 = a⁻¹ := rfl
  have hDminus : kleinActionDenom g (-Complex.I) = 2 * (a⁻¹)^2 := by
    norm_num [kleinActionDenom,h00,h01,h10,h11,mul_comm]
  have hDplus : kleinActionDenom g Complex.I = 2 * a^2 := by
    norm_num [kleinActionDenom,h00,h01,h10,h11,mul_comm]
  have hNminus : kleinActionNumer g (-Complex.I) = (2 * (a⁻¹)^2) • (-Complex.I) := by
    apply Complex.ext <;>
      simp only [kleinActionNumer,h00,h01,h10,h11,Complex.neg_re,Complex.neg_im,
        Complex.I_re,Complex.I_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  have hNplus : kleinActionNumer g Complex.I = (2 * a^2) • Complex.I := by
    apply Complex.ext <;>
      simp only [kleinActionNumer,h00,h01,h10,h11,Complex.I_re,Complex.I_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  constructor
  · change (kleinActionDenom g (-Complex.I))⁻¹ • kleinActionNumer g (-Complex.I) = _
    rw [hDminus,hNminus,smul_smul,inv_mul_cancel₀ (by dsimp [a]; positivity),one_smul]
  · change (kleinActionDenom g Complex.I)⁻¹ • kleinActionNumer g Complex.I = _
    rw [hDplus,hNplus,smul_smul,inv_mul_cancel₀ (by dsimp [a]; positivity),one_smul]

theorem actual_finite_wp_standard_klein_side_disk (j : Fin 3) : Side j ⊆ Disk :=
  fun _ h => actual_finite_wp_standard_klein_hull_disk
    ((actual_finite_wp_standard_klein_side_iff j _).mp h).1

private theorem side_shift_fixes_transformed_vertical_ideal (j : Fin 3) (t : ℝ)
    {q : ℂ} (hq : q ∈ Disk)
    (hFix : kleinAction (SpecialLinearGroup.mapGL ℝ (diagonal (-t))) q = q) :
    Shift j t (kleinAction (SpecialLinearGroup.mapGL ℝ (sideFrameSL j)) q) =
      kleinAction (SpecialLinearGroup.mapGL ℝ (sideFrameSL j)) q := by
  let A := sideFrameSL j
  change kleinAction (SpecialLinearGroup.mapGL ℝ (A * diagonal (-t) * A⁻¹))
    (kleinAction (SpecialLinearGroup.mapGL ℝ A) q) = _
  rw [← slKleinAction_mul_closed _ _ hq]
  rw [show A * diagonal (-t) * A⁻¹ * A = A * diagonal (-t) by group,
    slKleinAction_mul_closed _ _ hq,hFix]

private theorem side_shift_fixes_endpoints (j : Fin 3) (t : ℝ) :
    Shift j t (triangleKleinCorner j) = triangleKleinCorner j ∧
      Shift j t (triangleKleinCorner (j + 1)) = triangleKleinCorner (j + 1) := by
  have hA := side_frame_corner j 2
  have hB := side_frame_corner j 0
  change kleinAction (SpecialLinearGroup.mapGL ℝ (sideFrameSL j)) Complex.I =
    triangleKleinCorner (j + (2 + 1)) at hA
  change kleinAction (SpecialLinearGroup.mapGL ℝ (sideFrameSL j)) (-Complex.I) =
    triangleKleinCorner (j + (0 + 1)) at hB
  rw [show (2 : Fin 3) + 1 = 0 from rfl,add_zero] at hA
  rw [zero_add] at hB
  rw [←hA,←hB]
  exact ⟨side_shift_fixes_transformed_vertical_ideal j t (by simp)
    (diagonal_fixes_vertical_ideal (-t)).2,
    side_shift_fixes_transformed_vertical_ideal j t (by simp)
    (diagonal_fixes_vertical_ideal (-t)).1⟩

theorem actual_finite_wp_klein_side_translation_image (j : Fin 3) (t : ℝ) :
    Shift j t '' Side j = Side j := by
  change kleinAction _ '' segment ℝ (triangleKleinCorner j) (triangleKleinCorner (j + 1)) = _
  rw [kleinAction_image_segment_closed _ _ _ (triangleKleinCorner_norm j).le
       (triangleKleinCorner_norm (j + 1)).le]
  exact congrArg₂ (segment ℝ) (side_shift_fixes_endpoints j t).1
    (side_shift_fixes_endpoints j t).2

theorem actual_finite_wp_klein_side_translation_fix_ideal (j : Fin 3) (t : ℝ)
    {q : ℂ} (hq : q ∈ Side j) (hn : ‖q‖ = 1) : Shift j t q = q := by
  have hN : triangleKleinCorner j ≠ triangleKleinCorner (j + 1) := by
    intro h
    fin_cases j
    · have hr := congrArg Complex.re h
      norm_num [triangleKleinCorner,Fin.add_def] at hr
    · have hr := congrArg Complex.re h
      norm_num [triangleKleinCorner,Fin.add_def] at hr
    · have hi := congrArg Complex.im h
      norm_num [triangleKleinCorner,Fin.add_def] at hi
  have hOpen := openSegment_subset_ball_of_ne (z := (0 : ℂ)) (r := 1)
    (by rw [mem_closedBall_zero_iff,triangleKleinCorner_norm])
    (by rw [mem_closedBall_zero_iff,triangleKleinCorner_norm]) hN
  rw [actualFiniteWPStandardKleinSide,← insert_endpoints_openSegment] at hq
  rcases hq with rfl | rfl | hq
  · exact (side_shift_fixes_endpoints j t).1
  · exact (side_shift_fixes_endpoints j t).2
  · exact ((mem_ball_zero_iff.mp (hOpen hq)).ne hn).elim

theorem actual_finite_wp_klein_side_translation_zero (j : Fin 3) {q : ℂ} (hq : q ∈ Disk) :
    Shift j 0 q = q := by
  have hZero : diagonal 0 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [diagonal_val]
  simp only [actualFiniteWPKleinSideTranslation,sideTranslationSL,neg_zero,hZero,
    mul_one,mul_inv_cancel,map_one]
  exact kleinAction_one_closed hq

theorem actual_finite_wp_klein_side_translation_inv (j : Fin 3) (t : ℝ)
    {q : ℂ} (hq : q ∈ Disk) : Shift j (-t) (Shift j t q) = q := by
  rw [actualFiniteWPKleinSideTranslation,actualFiniteWPKleinSideTranslation,
    ←slKleinAction_mul_closed _ _ hq]
  have he : sideTranslationSL j (-t) * sideTranslationSL j t = 1 := by
    rw [sideTranslationSL,sideTranslationSL,neg_neg,←diagonal_inv]
    group
  rw [he,map_one,kleinAction_one_closed hq]

theorem actual_finite_wp_klein_side_translation_readout (j : Fin 3) (t s : ℝ) :
    Shift j t (klein (sidePoint j s)) = klein (sidePoint j (s + t)) := by
  rw [actualFiniteWPKleinSideTranslation,kleinAction_klein]
  change klein (sideTranslationSL j t • sidePoint j s) = _
  congr 1
  rw [← sideFrame_smul j s]
  change (sideFrameSL j * diagonal (-t) * (sideFrameSL j)⁻¹) •
    (sideFrameSL j • sidePoint 2 s) = _
  rw [←mul_smul,show sideFrameSL j * diagonal (-t) * (sideFrameSL j)⁻¹ * sideFrameSL j =
    sideFrameSL j * diagonal (-t) by group,mul_smul]
  have hAxis : diagonal (-t) • sidePoint 2 s = sidePoint 2 (s + t) := by
    change diagonal (-t) • axis (-s) = axis (-(s+t))
    rw [diagonal_axis,neg_add_rev,add_comm]
  rw [hAxis,←mk_smul]
  exact sideFrame_smul j (s+t)

theorem actual_finite_wp_klein_side_point_mem (j : Fin 3) (s : ℝ) :
    klein (sidePoint j s) ∈ Side j := by
  let z := sidePoint 2 s
  have hZ : klein z ∈ Side 2 := by
    apply (actual_finite_wp_standard_klein_side_iff 2 _).mpr
    have hHull : klein z ∈ actualFiniteWPStandardKleinHull := by
      rw [actualFiniteWPStandardKleinHull,actual_finite_wp_standard_klein_corners,
        ←mem_preimage,←triangleRegion_eq_klein_preimage_hull]
      exact sidePoint_mem 2 s
    exact ⟨hHull, by simp [z,klein,sidePoint]⟩
  let A := SpecialLinearGroup.mapGL ℝ (sideFrameSL j)
  have hImg : kleinAction A '' Side 2 = Side j := by
    change kleinAction A '' segment ℝ Complex.I (-Complex.I) = _
    rw [kleinAction_image_segment_closed _ _ _ (by simp) (by simp)]
    have h0 := side_frame_corner j 2
    have h1 := side_frame_corner j 0
    rw [show (2 : Fin 3) + 1 = 0 from rfl,add_zero] at h0
    rw [zero_add] at h1
    change kleinAction A Complex.I = triangleKleinCorner j at h0
    change kleinAction A (-Complex.I) = triangleKleinCorner (j + 1) at h1
    rw [h0,h1,actualFiniteWPStandardKleinSide]
  rw [←hImg]
  refine ⟨klein z,hZ,?_⟩
  rw [kleinAction_klein]
  change klein (sideFrameSL j • z) = _
  rw [←mk_smul]
  exact congrArg klein (sideFrame_smul j s)

private theorem continuous_side_translation_diagonal : Continuous diagonal := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  have hE : Continuous (fun t : ℝ => Real.exp (t / 2)) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  have hI : Continuous (fun t : ℝ => (Real.exp (t / 2))⁻¹) :=
    hE.inv₀ fun _ => Real.exp_ne_zero _
  change Continuous (fun t : ℝ => (diagonal t).val i j)
  simp_rw [diagonal_val]
  fin_cases i <;> fin_cases j
  · exact hE
  · exact continuous_const
  · exact continuous_const
  · exact hI

/-- The physical shift is jointly continuous in actual arclength and every closed-disk point. -/
theorem continuous_actual_finite_wp_klein_side_translation (j : Fin 3) :
    Continuous fun z : Disk × ℝ => Shift j z.2 z.1.val := by
  let g (z : Disk × ℝ) := SpecialLinearGroup.mapGL ℝ (sideTranslationSL j z.2)
  have hG : Continuous fun z : Disk × ℝ => sideTranslationSL j z.2 :=
    ((continuous_const.mul (continuous_side_translation_diagonal.comp
      continuous_snd.neg)).mul continuous_const)
  have hEntry (a b : Fin 2) : Continuous fun z : Disk × ℝ => g z a b := by
    change Continuous fun z : Disk × ℝ => (sideTranslationSL j z.2).val a b
    have h := (continuous_induced_rng.mp hG : Continuous fun z : Disk × ℝ =>
      (sideTranslationSL j z.2).val)
    exact (continuous_apply b).comp ((continuous_apply a).comp h)
  have hz : Continuous fun z : Disk × ℝ => z.1.val := continuous_subtype_val.comp continuous_fst
  have hn : Continuous fun z : Disk × ℝ => kleinActionNumer (g z) z.1.val := by
    let num (z : Disk × ℝ) := kleinActionNumer (g z) z.1.val
    have hr : Continuous fun z => (num z).re := by
      dsimp [num,kleinActionNumer]
      fun_prop
    have hi : Continuous fun z => (num z).im := by
      dsimp [num,kleinActionNumer]
      fun_prop
    have hc := Complex.equivRealProdCLM.symm.continuous.comp (hr.prodMk hi)
    exact hc.congr fun z => by
      simpa only [Function.comp_apply,Complex.equivRealProdCLM_symm_apply] using
        Complex.re_add_im (num z)
  have hd : Continuous fun z : Disk × ℝ => kleinActionDenom (g z) z.1.val := by
    unfold kleinActionDenom
    fun_prop
  exact (hd.inv₀ fun z =>
    (kleinActionDenom_pos_closed (g z) _ (mem_closedBall_zero_iff.mp z.1.property)).ne').smul hn

end WP.V5.Brownian.BC
