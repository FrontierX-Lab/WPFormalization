import Papers.WP.Proof.Geometry.HoroballKleinBoundary
import Papers.WP.Proof.Geometry.PrimitiveTailFrontier

/-! If an ideal frame has bounded height on a genuine deck orbit in a
cofinite surface, its physical ideal point is an original parabolic cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

private def actualVerticalRay (t : ℝ) : ℍ :=
  ⟨⟨0,Real.exp t⟩,Real.exp_pos t⟩

private theorem continuous_actualVerticalRay : Continuous actualVerticalRay := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have h (t : ℝ) : (actualVerticalRay t : ℂ) = Complex.ofReal (Real.exp t) * Complex.I := by
    apply Complex.ext
    · change 0 = Real.exp t * 0 - 0 * 1
      ring
    · change Real.exp t = Real.exp t * 1 + 0 * 0
      ring
  change Continuous (fun t => (actualVerticalRay t : ℂ))
  simp_rw [h]
  fun_prop

private theorem actual_vertical_ray_pole_mem_closure (T : ℝ) :
    Complex.I ∈ closure (klein '' (actualVerticalRay '' Ioi T)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let y := max (Real.exp T) (2 / ε + 1) + 1
  have hyT : Real.exp T < y := by
    have h := le_max_left (Real.exp T) (2 / ε + 1)
    dsimp only [y]
    linarith only [h]
  have hyB : 2 / ε + 1 < y := by
    have h := le_max_right (Real.exp T) (2 / ε + 1)
    dsimp only [y]
    linarith only [h]
  have hy : 0 < y := (Real.exp_pos T).trans hyT
  have hy1 : 1 < y := (lt_add_of_pos_left 1 (div_pos (by norm_num) hε)).trans hyB
  let t := Real.log y
  have ht : t ∈ Ioi T := by
    change T < Real.log y
    rw [←Real.log_exp T]
    exact Real.log_lt_log (Real.exp_pos T) hyT
  let w := actualVerticalRay t
  have hIm : w.im = y := Real.exp_log hy
  have hRe : w.re = 0 := rfl
  have hEq : klein w - Complex.I = (- (2 / (y ^ 2 + 1)) : ℝ) • Complex.I := by
    apply Complex.ext
    · change 2 * w.re / kleinDenom w - Complex.I.re =
        ((- (2 / (y ^ 2 + 1)) : ℝ) • Complex.I).re
      rw [hRe,mul_zero,zero_div,Complex.I_re,sub_zero,Complex.smul_re,Complex.I_re,smul_zero]
    · simp only [klein,kleinDenom,hRe,hIm,Complex.sub_im,Complex.I_im,Complex.smul_im,
        smul_eq_mul,mul_one]
      field_simp [show y ^ 2 + 1 ≠ 0 by positivity]
      ring
  refine ⟨klein w,⟨w,⟨t,ht,rfl⟩,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm,hEq,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_neg,
    abs_of_pos (by positivity)]
  have hY : 2 < y * ε := by
    have h := (div_lt_iff₀ hε).mp (by linarith only [hyB] : 2 / ε < y)
    exact h
  have hYY : y ≤ y ^ 2 + 1 := by nlinarith only [sq_nonneg (y - 1),hy1]
  apply (div_lt_iff₀ (by positivity : 0 < y ^ 2 + 1)).mpr
  exact hY.trans_le (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hYY hε.le)

set_option maxHeartbeats 2400000 in
-- A ray with no high orbit point escapes the actual compact truncated core into one true cusp lift.
/-- For a cofinite actual deck group, an ideal point whose frame height
is bounded on one deck orbit is an original primitive parabolic pole. -/
theorem actual_cofinite_bounded_orbit_height_pole_is_cusp (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (Q : SL(2, ℝ)) (z₀ : ℍ) (Y : ℝ)
    (hY : ∀ a : Γ, (Q⁻¹ • ((a : SL(2, ℝ)) • z₀)).im ≤ Y) :
    ∃ (g : Γ) (P : SL(2, ℝ)) (d : ℝ), g ∈ primitiveParabolics Γ ∧ d ≠ 0 ∧
      (inFrame P g = unipotent d ∨ inFrame P g = -unipotent d) ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I := by
  let K := deepParabolicTruncation Γ (1 / 8)
  let π := OrbitSurface.projection Γ
  have hK := isCompact_deepParabolicTruncation Γ hf (1 / 8) (by norm_num)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (π z₀)
  have hYpos : 0 < Y := (Q⁻¹ • (((1 : Γ) : SL(2, ℝ)) • z₀)).im_pos.trans_le (hY 1)
  let T := Real.log Y + R
  let path (t : ℝ) := Q • actualVerticalRay t
  let E := path '' Ioi T
  have hPath : Continuous path := (continuous_const_smul Q).comp continuous_actualVerticalRay
  have hE : IsPreconnected E := (convex_Ioi T).isPreconnected.image path hPath.continuousOn
  have hThin (x : ℍ) (hx : x ∈ E) : π x ∈ parabolicThinPart Γ (1 / 8) := by
    obtain ⟨t,ht,rfl⟩ := hx
    by_contra hNot
    have hDist : dist (π (path t)) (π z₀) ≤ R :=
      mem_closedBall.mp (hR (show π (path t) ∈ K from hNot))
    obtain ⟨b,hb⟩ := OrbitSurface.exists_dist_projection_eq Γ (path t) z₀
    let w := Q⁻¹ • ((b : SL(2, ℝ)) • z₀)
    have hClose : dist (actualVerticalRay t) w ≤ R := by
      have hIso := (isometry_smul ℍ Q⁻¹).dist_eq (path t) ((b : SL(2, ℝ)) • z₀)
      rw [show Q⁻¹ • path t = actualVerticalRay t from inv_smul_smul Q _] at hIso
      change dist (actualVerticalRay t) w = dist (path t) (b • z₀) at hIso
      exact hIso.trans_le (hb.symm.trans_le hDist)
    have hl := UpperHalfPlane.dist_log_im_le (actualVerticalRay t) w
    rw [Real.dist_eq,show (actualVerticalRay t).im = Real.exp t from rfl,Real.log_exp] at hl
    have hLog : Real.log w.im ≤ Real.log Y := Real.log_le_log w.im_pos (hY b)
    have hDiff := (le_abs_self (t - Real.log w.im)).trans (hl.trans hClose)
    change Real.log Y + R < t at ht
    linarith only [ht,hLog,hDiff]
  let x := path (T + 1)
  have hx : x ∈ E := ⟨T + 1,mem_Ioi.mpr (lt_add_one _),rfl⟩
  obtain ⟨g,hg,hxg⟩ := exists_primitive_small_mover_at_lift Γ (1 / 8) x (hThin x hx)
  let U := displacementRegion g (1 / 8)
  let V := ⋃ f : {f : Γ // f ∈ primitiveParabolics Γ ∧ f ≠ g ∧ f ≠ g⁻¹},
    displacementRegion f.val (1 / 8)
  have hDis : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hz hzV
    obtain ⟨f,hf⟩ := mem_iUnion.mp hzV
    have hG : dist z ((g : SL(2, ℝ)) • z) < 1 / 2 := by
      have h := hz
      change dist z ((g : SL(2, ℝ)) • z) < 2 * (1 / 8) at h
      linarith only [h]
    have hF : dist z ((f.val : SL(2, ℝ)) • z) < 1 / 2 := by
      change dist z ((f.val : SL(2, ℝ)) • z) < 2 * (1 / 8) at hf
      linarith only [hf]
    have he := primitive_parabolic_eq_or_inv_of_commute Γ g f.val hg.1 hg.2.1 hg.2.2
      f.property.1.1 f.property.1.2.2 (deck_commute_of_small_displacement Γ g f.val z hG hF)
    exact he.elim f.property.2.1 f.property.2.2
  have hCover : E ⊆ U ∪ V := by
    intro z hz
    obtain ⟨f,hf,hzf⟩ := exists_primitive_small_mover_at_lift Γ (1 / 8) z (hThin z hz)
    by_cases hfg : f = g
    · left
      change z ∈ displacementRegion g (1 / 8)
      exact hfg ▸ hzf
    by_cases hfg' : f = g⁻¹
    · left
      simpa only [hfg',Subgroup.coe_inv,displacementRegion_inv] using hzf
    · exact Or.inr (mem_iUnion.mpr ⟨⟨f,hf,hfg,hfg'⟩,hzf⟩)
  have hUE : E ⊆ U := hE.subset_left_of_subset_union
    (isOpen_displacementRegion _ _) (isOpen_iUnion (fun f => isOpen_displacementRegion _ _))
    hDis hCover ⟨x,hx,hxg⟩
  obtain ⟨P,d,hd,hForm⟩ := exists_nonzero_parabolic_frame Γ g hg
  let H := |d| / (2 * Real.sinh (1 / 8))
  have hH : 0 < H := div_pos (abs_pos.mpr hd)
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by norm_num)))
  have hHeight : E ⊆ {z : ℍ | H < (P⁻¹ • z).im} := by
    intro z hz
    have h := hUE hz
    change z ∈ displacementRegion g (1 / 8) at h
    rw [displacementRegion_horoball P g d _ (by norm_num) hForm] at h
    obtain ⟨w,hw,rfl⟩ := h
    change H < (P⁻¹ • (P • w)).im
    rwa [inv_smul_smul]
  let gQ := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let W := klein '' (actualVerticalRay '' Ioi T)
  have hDisk : W ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z,_,rfl⟩
    apply ball_subset_closedBall
    simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z
  have hImg : kleinAction gQ '' W = klein '' E := by
    ext z
    constructor
    · rintro ⟨_,⟨w,⟨t,ht,rfl⟩,rfl⟩,rfl⟩
      exact ⟨path t,⟨t,ht,rfl⟩,(kleinAction_klein gQ (actualVerticalRay t)).symm⟩
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨klein (actualVerticalRay t),⟨actualVerticalRay t,⟨t,ht,rfl⟩,rfl⟩,
        kleinAction_klein gQ (actualVerticalRay t)⟩
  have hClose : kleinAction gQ Complex.I ∈ closure (klein '' E) := by
    rw [←hImg,←kleinAction_image_closure gQ _ hDisk]
    exact ⟨Complex.I,actual_vertical_ray_pole_mem_closure T,rfl⟩
  have hNorm : ‖kleinAction gQ Complex.I‖ = 1 :=
    (kleinAction_norm_one_iff gQ (by simp)).mpr (by simp)
  exact ⟨g,P,d,hg,hd,hForm,ideal_mem_closure_klein_framed_height P H hH _ hNorm
    (closure_mono (image_mono hHeight) hClose)⟩

end WP.V5.Brownian.BC
