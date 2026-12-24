import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginJointArea
import Papers.WP.Proof.Geometry.SemiIdealBoundary

/-! The nearest-origin development has a genuine circular lower boundary
in the original half-plane frame. Compact positive-height windows see only
finitely many actual competing circles, modulo the original period. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

private def halfPlaneAt (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x,y⟩,hy⟩

variable (Γ : Subgroup SL(2, ℝ))

/-- The closed nearest-origin height cell in the width-one physical frame. -/
def originHeightCell (P : SL(2, ℝ)) : Set ℍ :=
  {z | ∀ a : Γ, (inFrame P (a : SL(2, ℝ)) • z).im ≤ z.im}

/-- The radius profile of the actual height bisector for this original deck
matrix. It is zero outside the corresponding semicircle's horizontal span. -/
def originCircleHeight (M : SL(2, ℝ)) (x : ℝ) : ℝ :=
  Real.sqrt (max 0 (1 - (M 1 0 * x + M 1 1)^2)) / |M 1 0|

private theorem frame_denom_sq (M : SL(2, ℝ)) (z : ℍ) :
    Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ M) z) =
      (M 1 0 * z.re + M 1 1)^2 + (M 1 0 * z.im)^2 := by
  change Complex.normSq ((M 1 0 : ℂ) * (z : ℂ) + M 1 1) = _
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]

private theorem frame_height_div (M : SL(2, ℝ)) (z : ℍ) :
    (M • z).im = z.im / ((M 1 0 * z.re + M 1 1)^2 + (M 1 0 * z.im)^2) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  change (g • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |M.val.det| * z.im / (Complex.normSq (UpperHalfPlane.denom g z)) = _
  rw [M.property,abs_one,one_mul,frame_denom_sq]

private theorem frame_height_le_iff (M : SL(2, ℝ)) (z : ℍ) :
    (M • z).im ≤ z.im ↔
      1 ≤ (M 1 0 * z.re + M 1 1)^2 + (M 1 0 * z.im)^2 := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  have hDen := Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero g z)
  change 0 < Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ M) z) at hDen
  rw [frame_denom_sq] at hDen
  rw [frame_height_div,div_le_iff₀ hDen]
  constructor
  · intro h
    exact (mul_le_mul_iff_left₀ z.im_pos).mp (by simpa [mul_comm] using h)
  · intro h
    simpa [mul_comm] using (mul_le_mul_iff_left₀ z.im_pos).mpr h

private theorem originCircleHeight_nonnegative (M : SL(2, ℝ)) (x : ℝ) :
    0 ≤ originCircleHeight M x := by
  unfold originCircleHeight
  positivity

private theorem originCircleHeight_le_iff (M : SL(2, ℝ)) (z : ℍ)
    (hC : M 1 0 ≠ 0) :
    originCircleHeight M z.re ≤ z.im ↔ (M • z).im ≤ z.im := by
  let c := M 1 0
  let A := (c * z.re + M 1 1)^2
  have hc : 0 < |c| := abs_pos.mpr hC
  have hY : 0 ≤ z.im * |c| := mul_nonneg z.im_pos.le hc.le
  have hSq : (z.im * |c|)^2 = (c * z.im)^2 := by
    rw [mul_pow,sq_abs,mul_comm,mul_pow]
  rw [originCircleHeight,div_le_iff₀ hc,← sq_le_sq₀ (Real.sqrt_nonneg _) hY,
    Real.sq_sqrt (le_max_left _ _),hSq,max_le_iff,frame_height_le_iff]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    exact ⟨sq_nonneg _,by linarith⟩

private theorem cusp_frame_action_zpow (P : SL(2, ℝ)) (p : Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (z : ℍ) (n : ℤ) :
    inFrame P ((p ^ n : Γ) : SL(2, ℝ)) • z = (n : ℝ) +ᵥ z := by
  have h := framed_parabolic_zpow P p 1 hForm n z
  rw [mul_one] at h
  change (P⁻¹ * (((p ^ n : Γ) : SL(2, ℝ))) * P) • z = _
  rw [mul_smul,mul_smul,Subgroup.coe_zpow,h,inv_smul_smul]

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem origin_height_le_max (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (z : ℍ) (a : Γ) : (inFrame P (a : SL(2, ℝ)) • z).im ≤ max z.im z.im⁻¹ := by
  by_cases ha : a ∈ Subgroup.zpowers p
  · obtain ⟨n,rfl⟩ := ha
    rw [cusp_frame_action_zpow Γ P p hForm z n,UpperHalfPlane.vadd_im]
    exact le_max_left _ _
  · exact (actual_unit_cusp_other_translate_height Γ P p a hp hForm ha z).trans (le_max_right _ _)

private theorem high_mem_originHeightCell (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    {z : ℍ} (h : 1 ≤ z.im) : z ∈ originHeightCell Γ P := by
  intro a
  exact (origin_height_le_max Γ P p hp hForm z a).trans
    (max_le le_rfl ((inv_le_one_of_one_le₀ h).trans h))

private theorem originCircleHeight_le_iff_unit (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (a : Γ) (z : ℍ) :
    originCircleHeight (inFrame P (a : SL(2, ℝ))) z.re ≤ z.im ↔
      (inFrame P (a : SL(2, ℝ)) • z).im ≤ z.im := by
  let M := inFrame P (a : SL(2, ℝ))
  by_cases hc : M 1 0 = 0
  · have hy : (M • halfPlaneAt z.re 1 one_pos).im ≤ 1 :=
      (high_mem_originHeightCell Γ P p hp hForm (z := halfPlaneAt z.re 1 one_pos) le_rfl) a
    have hA := (frame_height_le_iff M (halfPlaneAt z.re 1 one_pos)).mp hy
    have hB : (M • z).im ≤ z.im := (frame_height_le_iff M z).mpr (by
      simp [hc] at hA ⊢
      exact hA)
    have hL : originCircleHeight M z.re ≤ z.im := by
      rw [originCircleHeight,hc,abs_zero,div_zero]
      exact z.im_pos.le
    exact iff_of_true hL hB
  · exact originCircleHeight_le_iff M z hc

/-- The actual lower height is the upper envelope of the same deck
bisectors, with no polygon or contour parametrization input. -/
def originRedHeight (P : SL(2, ℝ)) (x : ℝ) : ℝ :=
  sSup (range (fun a : Γ => originCircleHeight (inFrame P (a : SL(2, ℝ))) x))

private theorem originCircleHeight_le_one (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (a : Γ) (x : ℝ) : originCircleHeight (inFrame P (a : SL(2, ℝ))) x ≤ 1 :=
  (originCircleHeight_le_iff_unit Γ P p hp hForm a (halfPlaneAt x 1 one_pos)).mpr
    ((high_mem_originHeightCell Γ P p hp hForm (z := halfPlaneAt x 1 one_pos) le_rfl) a)

/-- Each literal deck bisector profile lies below the actual red bottom. -/
theorem originCircleHeight_le_originRedHeight (P : SL(2,ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (a : Γ) (x : ℝ) :
    originCircleHeight (inFrame P (a : SL(2,ℝ))) x ≤ originRedHeight Γ P x := by
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨b,rfl⟩
    exact originCircleHeight_le_one Γ P p hp hForm b x
  · exact mem_range_self a

/-- Every actual red-bottom height is nonnegative, including the ideal
abscissas with zero height. -/
theorem originRedHeight_nonnegative (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (x : ℝ) :
    0 ≤ originRedHeight Γ P x := by
  let r (a : Γ) := originCircleHeight (inFrame P (a : SL(2, ℝ))) x
  have hBound : BddAbove (range r) :=
    ⟨1,fun _ ⟨a,ha⟩ => ha ▸ originCircleHeight_le_one Γ P p hp hForm a x⟩
  exact (originCircleHeight_nonnegative (inFrame P (1:Γ)) x).trans
    (le_csSup hBound (mem_range_self (1:Γ)))

/-- Every vertical ray enters the real origin cell at the stated height.
The equality includes positive-height boundary points. -/
theorem originHeightCell_mem_iff_redHeight (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (z : ℍ) : z ∈ originHeightCell Γ P ↔ originRedHeight Γ P z.re ≤ z.im := by
  let r (a : Γ) := originCircleHeight (inFrame P (a : SL(2, ℝ))) z.re
  have hBound : BddAbove (range r) :=
    ⟨1,fun _ ⟨a,ha⟩ => ha ▸ originCircleHeight_le_one Γ P p hp hForm a z.re⟩
  constructor
  · intro hz
    apply csSup_le (range_nonempty r)
    rintro _ ⟨a,rfl⟩
    exact (originCircleHeight_le_iff_unit Γ P p hp hForm a z).mpr (hz a)
  · intro hz a
    exact (originCircleHeight_le_iff_unit Γ P p hp hForm a z).mp
      ((le_csSup hBound (mem_range_self a)).trans hz)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem framed_left_period_smul (P : SL(2, ℝ)) (p : Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (z : ℍ) (a : Γ) (n : ℤ) :
    inFrame P ((p ^ n * a : Γ) : SL(2, ℝ)) • z =
      (n : ℝ) +ᵥ (inFrame P (a : SL(2, ℝ)) • z) := by
  have hEq : inFrame P ((p ^ n * a : Γ) : SL(2, ℝ)) =
      inFrame P ((p ^ n : Γ) : SL(2, ℝ)) * inFrame P (a : SL(2, ℝ)) := by
    simp only [inFrame,Subgroup.coe_mul]
    group
  rw [hEq,mul_smul,cusp_frame_action_zpow Γ P p hForm]

private theorem circleHeight_left_period (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (x : ℝ) (a : Γ) (n : ℤ) :
    originCircleHeight (inFrame P ((p ^ n * a : Γ) : SL(2, ℝ))) x =
      originCircleHeight (inFrame P (a : SL(2, ℝ))) x := by
  let A := inFrame P ((p ^ n * a : Γ) : SL(2, ℝ))
  let B := inFrame P (a : SL(2, ℝ))
  let r := originCircleHeight A x
  let s := originCircleHeight B x
  have hR : 0 ≤ r := originCircleHeight_nonnegative A x
  have hS : 0 ≤ s := originCircleHeight_nonnegative B x
  have hCmp (y : ℝ) (hy : 0 < y) : r ≤ y ↔ s ≤ y := by
    rw [show r ≤ y ↔ (A • halfPlaneAt x y hy).im ≤ y from
      originCircleHeight_le_iff_unit Γ P p hp hForm (p ^ n * a) (halfPlaneAt x y hy),
      show s ≤ y ↔ (B • halfPlaneAt x y hy).im ≤ y from
      originCircleHeight_le_iff_unit Γ P p hp hForm a (halfPlaneAt x y hy)]
    dsimp only [A,B]
    rw [framed_left_period_smul Γ P p hForm,UpperHalfPlane.vadd_im]
  change r = s
  by_contra hn
  have hPos : 0 < (r+s)/2 := by rcases lt_or_gt_of_ne hn with h | h <;> linarith
  have h := hCmp ((r+s)/2) hPos
  rcases lt_or_gt_of_ne hn with hl | hr
  · exact (not_le_of_gt (show (r+s)/2 < s by linarith)) (h.mp (by linarith))
  · exact (not_le_of_gt (show (r+s)/2 < r by linarith)) (h.mpr (by linarith))

/-- At any fixed positive height and bounded horizontal window, all
original transforms that reach a positive target height have finitely
many representatives modulo the physical left cusp period. -/
theorem actual_origin_height_candidates_finite_on_window (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (l r h k : ℝ) (hk : 0 < k) :
    ∃ F : Finset Γ, ∀ z : ℍ, z.re ∈ Icc l r → z.im = h → ∀ a : Γ,
      k ≤ (inFrame P (a : SL(2, ℝ)) • z).im →
      ∃ b ∈ F, ∃ n : ℤ, b = p ^ n * a ∧
        (inFrame P (b : SL(2, ℝ)) • z).im = (inFrame P (a : SL(2, ℝ)) • z).im := by
  classical
  let Y := max h h⁻¹
  let K := (cuspCoordinates P).symm '' (Icc l r ×ˢ ({Real.log h} : Set ℝ))
  let L := (cuspCoordinates P).symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (Real.log k) (Real.log Y))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_singleton).image
    (cuspCoordinates P).symm.continuous
  have hL : IsCompact L := (isCompact_Icc.prod isCompact_Icc).image
    (cuspCoordinates P).symm.continuous
  let hFinite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hL
  refine ⟨hFinite.toFinset,?_⟩
  intro z hx hz a hAct
  let w := inFrame P (a : SL(2, ℝ)) • z
  obtain ⟨n,hn⟩ := exists_signed_period_reduce 1 one_ne_zero 0 w.re
  let b := p ^ n * a
  have hW : inFrame P (b : SL(2, ℝ)) • z = (n : ℝ) +ᵥ w :=
    framed_left_period_smul Γ P p hForm z a n
  have hIm : (inFrame P (b : SL(2, ℝ)) • z).im = w.im := by
    rw [hW,UpperHalfPlane.vadd_im]
  refine ⟨b,hFinite.mem_toFinset.mpr ?_,n,rfl,hIm⟩
  have hZ : P • z ∈ K := by
    refine ⟨cuspCoordinates P (P • z),?_,(cuspCoordinates P).symm_apply_apply _⟩
    change (P⁻¹ • (P • z)).re ∈ Icc l r ∧
      Real.log (P⁻¹ • (P • z)).im ∈ ({Real.log h} : Set ℝ)
    rw [inv_smul_smul,hz]
    exact ⟨hx,rfl⟩
  refine ⟨b • (P • z),⟨⟨P • z,hZ,rfl⟩,?_⟩⟩
  refine ⟨cuspCoordinates P (b • (P • z)),?_,(cuspCoordinates P).symm_apply_apply _⟩
  have hB : P⁻¹ • (b • (P • z)) = inFrame P (b : SL(2, ℝ)) • z := by
    simp only [inFrame,mul_smul]
    rfl
  change (P⁻¹ • (b • (P • z))).re ∈ Icc (0 : ℝ) 1 ∧
    Real.log (P⁻¹ • (b • (P • z))).im ∈ Icc (Real.log k) (Real.log Y)
  rw [hB]
  constructor
  · rw [hW,UpperHalfPlane.vadd_re]
    have hn' : 0 ≤ (n : ℝ) + w.re ∧ (n : ℝ) + w.re < 1 := by
      simpa only [mul_one,abs_one,zero_add,add_comm w.re] using hn
    exact ⟨hn'.1,hn'.2.le⟩
  · refine ⟨?_,Real.log_le_log (inFrame P (b : SL(2, ℝ)) • z).im_pos ?_⟩
    · rw [hIm]
      exact Real.log_le_log hk hAct
    · simpa only [hz,Y] using origin_height_le_max Γ P p hp hForm z b

/-- The physical width-one height maximum is achieved by an original
deck matrix at every point of the complete half-plane. -/
theorem actual_origin_height_maximum_attained (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (z : ℍ) :
    ∃ a : Γ, ∀ b : Γ, (inFrame P (b : SL(2, ℝ)) • z).im ≤ (inFrame P (a : SL(2, ℝ)) • z).im := by
  obtain ⟨F,hF⟩ := actual_origin_height_candidates_finite_on_window Γ P p hp hForm
    z.re z.re z.im z.im z.im_pos
  let f (a : Γ) := (inFrame P (a : SL(2, ℝ)) • z).im
  have h₁ : f 1 = z.im := by simp [f,inFrame]
  obtain ⟨b,hb,_,_,hb'⟩ := hF z ⟨le_rfl,le_rfl⟩ rfl 1 (by exact h₁.ge)
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image F f ⟨b,hb⟩
  have hBase : z.im ≤ f a := by
    have hEq : f b = z.im := hb'.trans h₁
    rw [←hEq]
    exact ha b hb
  refine ⟨a,fun c => ?_⟩
  change f c ≤ f a
  by_cases h : z.im ≤ f c
  · obtain ⟨d,hd,_,_,hEq⟩ := hF z ⟨le_rfl,le_rfl⟩ rfl c h
    exact hEq.symm.trans_le (ha d hd)
  · exact (le_of_not_ge h).trans hBase

/-- The genuine original nearest-origin cells cover the full developed
half-plane under their actual framed deck translates. -/
theorem actual_origin_height_cells_cover (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (z : ℍ) :
    ∃ a : Γ, inFrame P (a : SL(2, ℝ)) • z ∈ originHeightCell Γ P := by
  obtain ⟨a,ha⟩ := actual_origin_height_maximum_attained Γ P p hp hForm z
  refine ⟨a,fun b => ?_⟩
  have hab : inFrame P (b : SL(2, ℝ)) * inFrame P (a : SL(2, ℝ)) =
      inFrame P ((b * a : Γ) : SL(2, ℝ)) := by
    simp only [inFrame,Subgroup.coe_mul]
    group
  rw [←mul_smul,hab]
  exact ha (b * a)

/-- On every compact horizontal window and above any positive height,
the true developed boundary bisectors come from finitely many original
deck matrices modulo the physical cusp period. -/
theorem actual_origin_circles_finite_on_window (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (l r h : ℝ) (hh : 0 < h) :
    ∃ F : Finset Γ, ∀ x ∈ Icc l r, ∀ a : Γ,
      h < originCircleHeight (inFrame P (a : SL(2, ℝ))) x →
      ∃ b ∈ F, originCircleHeight (inFrame P (b : SL(2, ℝ))) x =
        originCircleHeight (inFrame P (a : SL(2, ℝ))) x := by
  obtain ⟨F,hF⟩ := actual_origin_height_candidates_finite_on_window Γ P p hp hForm l r h h hh
  refine ⟨F,?_⟩
  intro x hx a hAct
  let z := halfPlaneAt x h hh
  have hW : h ≤ (inFrame P (a : SL(2, ℝ)) • z).im := by
    apply (lt_of_not_ge ?_).le
    intro hBad
    exact hAct.not_ge ((originCircleHeight_le_iff_unit Γ P p hp hForm a z).mpr hBad)
  obtain ⟨b,hb,n,hEq,_⟩ := hF z hx rfl a hW
  refine ⟨b,hb,?_⟩
  rw [hEq]
  exact circleHeight_left_period Γ P p hp hForm x a n

/-- The actual vertical-entry height is Borel in the horizontal
coordinate, including abscissas at which the infimum height is zero. -/
theorem measurable_originRedHeight (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    Measurable (originRedHeight Γ P) := by
  apply measurable_of_Ioi
  intro y
  let height (a : Γ) (x : ℝ) := originCircleHeight (inFrame P (a : SL(2, ℝ))) x
  have hMeas (a : Γ) : Measurable (height a) := by
    dsimp only [height,originCircleHeight]
    fun_prop
  have hEq : originRedHeight Γ P ⁻¹' Ioi y = ⋃ a : Γ, height a ⁻¹' Ioi y := by
    ext x
    rw [mem_iUnion]
    change y < originRedHeight Γ P x ↔ ∃ a, y < height a x
    constructor
    · intro h
      by_contra! hAll
      exact (not_le_of_gt h) (csSup_le (range_nonempty _) (by
        rintro _ ⟨a,rfl⟩
        exact hAll a))
    · rintro ⟨a,ha⟩
      apply ha.trans_le (le_csSup ?_ (mem_range_self a))
      exact ⟨1,by rintro _ ⟨b,rfl⟩; exact originCircleHeight_le_one Γ P p hp hForm b x⟩
  rw [hEq]
  exact MeasurableSet.iUnion (fun a => hMeas a measurableSet_Ioi)

private theorem originCircleHeight_equation (M : SL(2, ℝ)) (x : ℝ)
    (hx : 0 < originCircleHeight M x) :
    M 1 0 ≠ 0 ∧ (M 1 0 * x + M 1 1)^2 +
      (M 1 0 * originCircleHeight M x)^2 = 1 := by
  let c := M 1 0
  let d := M 1 1
  let u := (c*x+d)^2
  let y := originCircleHeight M x
  have hc : c ≠ 0 := by
    intro hn
    have hZero : y = 0 := by
      change Real.sqrt (max 0 (1 - u)) / |c| = 0
      simp [hn]
    exact hx.ne' hZero
  have hu : 0 < 1 - u := by
    by_contra! hLow
    have hZero : y = 0 := by
      change Real.sqrt (max 0 (1 - u)) / |c| = 0
      simp [max_eq_left hLow]
    exact hx.ne' hZero
  have hEq : y * |c| = Real.sqrt (1-u) := by
    change Real.sqrt (max 0 (1 - u)) / |c| * |c| = _
    rw [max_eq_right hu.le,div_mul_cancel₀ _ (abs_ne_zero.mpr hc)]
  have hSq := congrArg (fun x : ℝ => x^2) hEq
  simp only [mul_pow,sq_abs,Real.sq_sqrt hu.le] at hSq
  refine ⟨hc,?_⟩
  change u + (c*y)^2 = 1
  rw [mul_pow,mul_comm]
  linarith

/-- On every compact horizontal window and above any positive height, the
true developed lower boundary is realized by a finite family of the
original geodesic bisectors, each an actual circle in the common frame. -/
theorem actual_origin_redHeight_attained_on_finite_circles (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (l r h : ℝ) (hh : 0 < h) :
    ∃ F : Finset Γ, ∀ x ∈ Icc l r, h < originRedHeight Γ P x →
      ∃ a ∈ F, let M := inFrame P (a : SL(2, ℝ))
        M 1 0 ≠ 0 ∧ originCircleHeight M x = originRedHeight Γ P x ∧
          (M 1 0*x+M 1 1)^2 + (M 1 0*originRedHeight Γ P x)^2 = 1 := by
  obtain ⟨F,hFinite⟩ := actual_origin_circles_finite_on_window Γ P p hp hForm l r h hh
  refine ⟨F,?_⟩
  intro x hx hy
  let R (a : Γ) := originCircleHeight (inFrame P (a : SL(2, ℝ))) x
  have hSome : ∃ a : Γ, h < R a := by
    by_contra! hAll
    exact (not_le_of_gt hy) (csSup_le (range_nonempty R) (fun _ ⟨a,ha⟩ => ha ▸ hAll a))
  obtain ⟨b,hb⟩ := hSome
  obtain ⟨b',hbF,hb'⟩ := hFinite x hx b hb
  obtain ⟨a,haF,hMax⟩ := Finset.exists_max_image F R ⟨b',hbF⟩
  change R b' = R b at hb'
  have haTop : h < R a := by
    rw [← hb'] at hb
    exact hb.trans_le (hMax b' hbF)
  have hBound : BddAbove (range R) :=
    ⟨1,fun _ ⟨b,hb⟩ => hb ▸ originCircleHeight_le_one Γ P p hp hForm b x⟩
  have hEq : R a = originRedHeight Γ P x := by
    apply le_antisymm (le_csSup hBound (mem_range_self a))
    apply csSup_le (range_nonempty R)
    rintro _ ⟨b,rfl⟩
    by_cases hb : h < R b
    · obtain ⟨b',hb',hEq⟩ := hFinite x hx b hb
      change R b' = R b at hEq
      rw [← hEq]
      exact hMax b' hb'
    · exact (le_of_not_gt hb).trans haTop.le
  have hCirc := originCircleHeight_equation (inFrame P (a : SL(2, ℝ))) x (hh.trans haTop)
  refine ⟨a,haF,hCirc.1,hEq,?_⟩
  rw [← hEq]
  exact hCirc.2

/-- In the actual origin cell, the physical red graph is exactly
where a nonstabilizing original deck translate has the same height. -/
theorem originRedHeight_eq_height_iff_nonstabilizing_tie (P : SL(2,ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    {z : ℍ} (hz : z ∈ originHeightCell Γ P) :
    z.im = originRedHeight Γ P z.re ↔
      ∃ a : Γ, let M := inFrame P (a : SL(2,ℝ))
        M 1 0 ≠ 0 ∧ (M • z).im = z.im := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := actual_origin_redHeight_attained_on_finite_circles Γ P p hp hForm
      z.re z.re (z.im/2) (half_pos z.im_pos)
    obtain ⟨a,_,hc,_,he⟩ := hF z.re ⟨le_rfl,le_rfl⟩ (by
      rw [←h]
      exact half_lt_self z.im_pos)
    let M := inFrame P (a : SL(2,ℝ))
    change (M 1 0*z.re+M 1 1)^2+(M 1 0*originRedHeight Γ P z.re)^2=1 at he
    rw [←h] at he
    refine ⟨a,hc,?_⟩
    change (M • z).im = z.im
    rw [frame_height_div,he,div_one]
  · rintro ⟨a,hc,he⟩
    let M := inFrame P (a : SL(2,ℝ))
    let D := (M 1 0*z.re+M 1 1)^2+(M 1 0*z.im)^2
    have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero hc z.im_pos.ne'))
    change (M • z).im = z.im at he
    rw [frame_height_div,div_eq_iff hD.ne'] at he
    have hOne : D = 1 := mul_left_cancel₀ z.im_pos.ne' (by simpa only [mul_one] using he.symm)
    have hSq : 1-(M 1 0*z.re+M 1 1)^2 = (M 1 0*z.im)^2 := by
      dsimp [D] at hOne
      linarith only [hOne]
    have hR : originCircleHeight M z.re = z.im := by
      unfold originCircleHeight
      rw [hSq,max_eq_right (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos z.im_pos]
      exact mul_div_cancel_left₀ z.im (abs_ne_zero.mpr hc)
    have hLow := originCircleHeight_le_originRedHeight Γ P p hp hForm a z.re
    change originCircleHeight M z.re ≤ originRedHeight Γ P z.re at hLow
    rw [hR] at hLow
    exact le_antisymm hLow ((originHeightCell_mem_iff_redHeight Γ P p hp hForm z).mp hz)

open Common WP.V5.Brownian.BC.Geometry in
/-- On the original strict finite surface, the actual framed lower
boundary above any positive observation height comes from finitely many
literal original deck semicircles. -/
theorem finiteOrigin_actual_redHeight_attained_on_finite_circles
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (l r h : ℝ) (hh : 0 < h) :
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    ∃ F : Finset Γ, ∀ x ∈ Icc l r, h < originRedHeight Γ P x →
      ∃ a ∈ F, let M := inFrame P (a : SL(2, ℝ))
        M 1 0 ≠ 0 ∧ originCircleHeight M x = originRedHeight Γ P x ∧
          (M 1 0*x+M 1 1)^2 + (M 1 0*originRedHeight Γ P x)^2 = 1 := by
  intro Γ P
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  exact actual_origin_redHeight_attained_on_finite_circles Γ P p hp hForm l r h hh

/-- The strict epigraph of the actual red bottom, in the physical
half-open period, belongs to the original height-selected domain. -/
theorem originSectionRegion_of_above_redHeight (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    {z : ℍ} (hx : z.re ∈ Ico (0:ℝ) 1) (hy : originRedHeight Γ P z.re < z.im) :
    P • z ∈ originSectionRegion Γ P := by
  have hBase : P⁻¹ • (P • z) = z := inv_smul_smul _ _
  have hSite (a : Γ) : P⁻¹ • (a • (P • z)) = inFrame P (a : SL(2, ℝ)) • z := by
    simp only [inFrame,mul_smul]
    rfl
  have hCell := (originHeightCell_mem_iff_redHeight Γ P p hp hForm z).mpr hy.le
  refine ⟨by simpa only [hBase] using hx,?_,?_⟩
  · intro a
    simpa only [hBase,hSite] using hCell a
  · intro a haRe haIm
    let M := inFrame P (a : SL(2, ℝ))
    simp only [hBase,hSite] at haRe haIm ⊢
    have hC : M 1 0 = 0 := by
      by_contra! hc
      have hEqual :=
        (originRedHeight_eq_height_iff_nonstabilizing_tie Γ P p hp hForm hCell).mpr
          ⟨a,hc,haIm⟩
      exact (ne_of_lt hy) hEqual.symm
    obtain ⟨n, rfl⟩ := upper_in_frame_is_power Γ P p a hp hForm hC
    rw [cusp_frame_action_zpow Γ P p hForm z n, UpperHalfPlane.vadd_re] at haRe ⊢
    have hn₁ : (-1 : ℤ) < n := by
      exact_mod_cast (show (-1:ℝ) < (n:ℝ) by linarith only [haRe.1,hx.2])
    have hn₂ : n < (1 : ℤ) := by
      exact_mod_cast (show (n:ℝ) < (1:ℝ) by linarith only [haRe.2,hx.1])
    have hn : n = 0 := by omega
    simp [hn]

open Common WP.V5.Brownian.BC.Geometry in
/-- The center vertical intersects the unit-level horocycles of the two
original lifts at heights `1` and `r²`. Their connector has length
`-2 log r`, and its midpoint reaches the comparison circle's top
height `r`. This uses the original common unit-width frame. -/
theorem finiteOrigin_actual_comparison_circle_connector
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    ∀ a : Γ, let M := inFrame P (a : SL(2,ℝ))
      M 1 0 ≠ 0 →
      let x := -M 1 1 / M 1 0
      let r := 1 / |M 1 0|
      ∃ z₀ zₘ z₁ : ℍ,
         z₀.re = x ∧ zₘ.re = x ∧ z₁.re = x ∧
         z₀.im = 1 ∧ zₘ.im = r ∧ z₁.im = r^2 ∧
         (M • z₁).im = 1 ∧ (M • zₘ).im = zₘ.im ∧
         originCircleHeight M zₘ.re = zₘ.im ∧
         dist z₀ zₘ = -Real.log r ∧ dist zₘ z₁ = -Real.log r ∧
         dist z₀ z₁ = -2 * Real.log r := by
  intro Γ P a M hc x r
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hr : 0 < r := one_div_pos.mpr (abs_pos.mpr hc)
  have hX : M 1 0 * x + M 1 1 = 0 := by
    change M 1 0 * (-M 1 1 / M 1 0) + M 1 1 = 0
    rw [mul_comm,div_mul_cancel₀ _ hc,neg_add_cancel]
  have hRadius : originCircleHeight M x = r := by
    rw [originCircleHeight,hX,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero,
      max_eq_right zero_le_one,Real.sqrt_one]
  have hRle : r ≤ 1 := by
    rw [←hRadius]
    exact originCircleHeight_le_one Γ P p hp hForm a x
  have hSquare : (M 1 0)^2*r^2 = 1 := by
    dsimp only [r]
    rw [div_pow,one_pow,sq_abs,mul_one_div_cancel (pow_ne_zero _ hc)]
  let z₀ : ℍ := ⟨⟨x,1⟩,one_pos⟩
  let zₘ : ℍ := ⟨⟨x,r⟩,hr⟩
  let z₁ : ℍ := ⟨⟨x,r^2⟩,pow_pos hr _⟩
  have heₘ : (M • zₘ).im = zₘ.im := by
    rw [frame_height_div]
    change r / ((M 1 0 * x + M 1 1)^2 + (M 1 0 * r)^2) = r
    rw [hX,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,mul_pow,hSquare,div_one]
  have he₁ : (M • z₁).im = 1 := by
    rw [frame_height_div]
    change r^2 / ((M 1 0 * x + M 1 1)^2 + (M 1 0 * r^2)^2) = 1
    have hDen : (M 1 0 * r^2)^2 = r^2 := by
      calc
        _ = ((M 1 0)^2*r^2)*r^2 := by ring
        _ = _ := by rw [hSquare,one_mul]
    rw [hX,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,hDen,
      div_self (pow_ne_zero _ hr.ne')]
  have hLog : Real.log r ≤ 0 := Real.log_nonpos hr.le hRle
  refine ⟨z₀,zₘ,z₁,rfl,rfl,rfl,rfl,rfl,rfl,he₁,heₘ,hRadius,?_,?_,?_⟩
  · rw [UpperHalfPlane.dist_of_re_eq (show z₀.re = zₘ.re by rfl),Real.dist_eq]
    change |Real.log 1 - Real.log r| = -Real.log r
    rw [Real.log_one,zero_sub,abs_of_nonneg (neg_nonneg.mpr hLog)]
  · rw [UpperHalfPlane.dist_of_re_eq (show zₘ.re = z₁.re by rfl),Real.dist_eq]
    change |Real.log r - Real.log (r^2)| = -Real.log r
    rw [Real.log_pow,abs_of_nonneg (by push_cast; linarith only [hLog])]
    push_cast
    ring
  · rw [UpperHalfPlane.dist_of_re_eq (show z₀.re = z₁.re by rfl),Real.dist_eq]
    change |Real.log 1 - Real.log (r^2)| = -2 * Real.log r
    rw [Real.log_one,Real.log_pow,abs_of_nonneg (by push_cast; linarith only [hLog])]
    push_cast; ring

private def redCircleSlope (M : SL(2, ℝ)) : ℝ := -2*(M 1 1 / M 1 0)

private def redCircleConstant (M : SL(2, ℝ)) : ℝ :=
  (1 / M 1 0)^2 - (M 1 1 / M 1 0)^2

private def redCircleAffine (M : SL(2, ℝ)) (x : ℝ) : ℝ :=
  redCircleSlope M*x + redCircleConstant M

private theorem originCircleHeight_sq_eq {M : SL(2, ℝ)} (hc : M 1 0 ≠ 0) (x : ℝ) :
    originCircleHeight M x ^ 2 = max 0 (redCircleAffine M x - x^2) := by
  have hNorm : (1-(M 1 0*x+M 1 1)^2)/(M 1 0)^2 = redCircleAffine M x-x^2 := by
    unfold redCircleAffine redCircleSlope redCircleConstant
    field_simp [hc]
    ring
  rw [originCircleHeight,div_pow,Real.sq_sqrt (le_max_left _ _),sq_abs,←hNorm]
  by_cases hb : 0 ≤ 1-(M 1 0*x+M 1 1)^2
  · rw [max_eq_right hb,max_eq_right (div_nonneg hb (sq_nonneg _))]
  · have hb' := (le_of_not_ge hb)
    rw [max_eq_left hb',max_eq_left (div_nonpos_of_nonpos_of_nonneg hb' (sq_nonneg _)),zero_div]

private def redCircleCrossing (A B : SL(2, ℝ)) : ℝ :=
  (redCircleConstant B-redCircleConstant A)/(redCircleSlope A-redCircleSlope B)

private theorem red_circle_order_on_interval (A B : SL(2, ℝ)) {u v m x : ℝ}
    (hm : m ∈ Ioo u v) (hx : x ∈ Ioo u v)
    (hAway : redCircleSlope A ≠ redCircleSlope B → redCircleCrossing A B ∉ Ioo u v)
    (hAt : redCircleAffine B m ≤ redCircleAffine A m) :
    redCircleAffine B x ≤ redCircleAffine A x := by
  by_cases hs : redCircleSlope A = redCircleSlope B
  · simp only [redCircleAffine,hs,add_le_add_iff_left] at hAt ⊢
    exact hAt
  let k := redCircleCrossing A B
  let s := redCircleSlope A-redCircleSlope B
  have hFactor (y : ℝ) : redCircleAffine A y-redCircleAffine B y = s*(y-k) := by
    unfold redCircleAffine
    dsimp [s,k,redCircleCrossing]
    field_simp [sub_ne_zero.mpr hs]
    ring
  have hAt' : 0 ≤ s*(m-k) := by rw [←hFactor,sub_nonneg]; exact hAt
  apply sub_nonneg.mp
  rw [hFactor]
  by_cases hku : k ≤ u
  · have hmK : 0 < m-k := sub_pos.mpr (hku.trans_lt hm.1)
    have hxK : 0 ≤ x-k := sub_nonneg.mpr (hku.trans hx.1.le)
    exact mul_nonneg ((mul_nonneg_iff_of_pos_right hmK).mp hAt') hxK
  · have hvk : v ≤ k := le_of_not_gt fun hv => hAway hs ⟨lt_of_not_ge hku,hv⟩
    have hmK : m-k < 0 := sub_neg.mpr (hm.2.trans_le hvk)
    have hxK : x-k ≤ 0 := sub_nonpos.mpr (hx.2.le.trans hvk)
    have hs' : 0 ≤ -s := (mul_nonneg_iff_of_pos_right (neg_pos.mpr hmK)).mp
      (by simpa only [neg_mul_neg] using hAt')
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonneg.mp hs') hxK

/-- At a genuine simultaneous tie, the circle with the smaller ideal
abscissa lies on the left and the other one lies on the right. The source
conditions are the physical height inequalities in the same frame. -/
theorem actual_origin_red_two_circles_cross_in_pole_order (A B : SL(2,ℝ))
    (hA : A 1 0 ≠ 0) (hB : B 1 0 ≠ 0)
    (hPole : -(A 1 1/A 1 0) < -(B 1 1/B 1 0)) (u : ℍ)
    (huA : (A • u).im = u.im) (huB : (B • u).im = u.im) :
    (∀ z : ℍ, (A • z).im = z.im → (B • z).im ≤ z.im → z.re ≤ u.re) ∧
      (∀ z : ℍ, (B • z).im = z.im → (A • z).im ≤ z.im → u.re ≤ z.re) := by
  let E (M : SL(2,ℝ)) (z : ℍ) := (M 1 0*z.re+M 1 1)^2+(M 1 0*z.im)^2
  have hE (M : SL(2,ℝ)) (hM : M 1 0 ≠ 0) (z : ℍ) :
      E M z = 1+(M 1 0)^2*(z.re^2+z.im^2-redCircleAffine M z.re) := by
    dsimp only [E,redCircleAffine,redCircleSlope,redCircleConstant]
    field_simp [hM]
    ring
  have hLe (M : SL(2,ℝ)) (hM : M 1 0 ≠ 0) (z : ℍ) (hz : (M • z).im ≤ z.im) :
      redCircleAffine M z.re ≤ z.re^2+z.im^2 := by
    have h : 1 ≤ E M z := (frame_height_le_iff M z).mp hz
    rw [hE M hM] at h
    have hn : 0 ≤ (M 1 0)^2*(z.re^2+z.im^2-redCircleAffine M z.re) := by linarith only [h]
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hM)).mp hn)
  have hEq (M : SL(2,ℝ)) (hM : M 1 0 ≠ 0) (z : ℍ) (hz : (M • z).im = z.im) :
      redCircleAffine M z.re = z.re^2+z.im^2 := by
    have hPos : 0 < E M z := add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero hM z.im_pos.ne'))
    have h : z.im/E M z = z.im := (frame_height_div M z).symm.trans hz
    have hN := (div_eq_iff hPos.ne').mp h
    have hn : E M z = 1 := mul_left_cancel₀ z.im_pos.ne' (by simpa only [mul_one] using hN.symm)
    rw [hE M hM] at hn
    have hm : (M 1 0)^2*(z.re^2+z.im^2-redCircleAffine M z.re) = 0 := by linarith only [hn]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hM))).symm
  have huEq := (hEq B hB u huB).trans (hEq A hA u huA).symm
  have hSlope : 0 < redCircleSlope B-redCircleSlope A := by
    unfold redCircleSlope
    linarith only [hPole]
  have hOrder (x : ℝ) : redCircleAffine B x-redCircleAffine A x =
      (redCircleSlope B-redCircleSlope A)*(x-u.re) := by
    unfold redCircleAffine at huEq ⊢
    linear_combination huEq
  constructor
  · intro z hzA hzB
    have h : redCircleAffine B z.re-redCircleAffine A z.re ≤ 0 :=
      sub_nonpos.mpr ((hLe B hB z hzB).trans_eq (hEq A hA z hzA).symm)
    rw [hOrder] at h
    by_contra! hh
    exact h.not_gt (mul_pos hSlope (sub_pos.mpr hh))
  · intro z hzB hzA
    have h : 0 ≤ redCircleAffine B z.re-redCircleAffine A z.re :=
      sub_nonneg.mpr ((hLe A hA z hzA).trans_eq (hEq B hB z hzB).symm)
    rw [hOrder] at h
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hSlope).mp h)

/-- Away from finitely many genuine circle crossings, every interval
of the original red bottom at positive height is a single physical
semicircle. The same deck element works throughout the interval. -/
theorem actual_origin_redHeight_piecewise_circle_on_window
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (l r h : ℝ) (hh : 0 < h) :
    ∃ breaks : Finset ℝ, ∀ u v, u < v → Ioo u v ⊆ Icc l r →
      Disjoint (Ioo u v) (↑breaks : Set ℝ) →
      (∀ x ∈ Ioo u v, h < originRedHeight Γ P x) →
      ∃ a : Γ, let M := inFrame P (a : SL(2, ℝ))
        M 1 0 ≠ 0 ∧ ∀ x ∈ Ioo u v, originCircleHeight M x = originRedHeight Γ P x ∧
          (M 1 0*x+M 1 1)^2 + (M 1 0*originRedHeight Γ P x)^2 = 1 := by
  classical
  let M (a : Γ) := inFrame P (a : SL(2, ℝ))
  obtain ⟨F,hF⟩ := actual_origin_redHeight_attained_on_finite_circles Γ P p hp hForm l r h hh
  let pairs := (F.product F).filter fun (a,b) => redCircleSlope (M a) ≠ redCircleSlope (M b)
  let breaks := pairs.image (fun (a,b) => redCircleCrossing (M a) (M b))
  refine ⟨breaks,?_⟩
  intro u v huv hInside hDis hPositive
  let m := (u+v)/2
  have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  obtain ⟨a,haF,haC,haM,_⟩ := hF m (hInside hm) (hPositive m hm)
  have hBound (x : ℝ) : BddAbove (range fun a : Γ => originCircleHeight (M a) x) :=
    ⟨1,fun _ ⟨b,hb⟩ => hb ▸ originCircleHeight_le_one Γ P p hp hForm b x⟩
  have hLe (x : ℝ) (b : Γ) : originCircleHeight (M b) x ≤ originRedHeight Γ P x :=
    le_csSup (hBound x) (mem_range_self b)
  have hStrict : 0 < originCircleHeight (M a) m := by
    change originCircleHeight (M a) m = originRedHeight Γ P m at haM
    rw [haM]
    exact hh.trans (hPositive m hm)
  have hmA : 0 ≤ redCircleAffine (M a) m - m^2 := by
    by_contra! hNeg
    have hs := originCircleHeight_sq_eq haC m
    rw [max_eq_left hNeg.le] at hs
    exact (sq_pos_of_pos hStrict).ne' hs
  refine ⟨a,haC,?_⟩
  intro x hx
  obtain ⟨b,hbF,hbC,hbX,_⟩ := hF x (hInside hx) (hPositive x hx)
  change originCircleHeight (M b) x = originRedHeight Γ P x at hbX
  have hAty : originCircleHeight (M b) m ≤ originCircleHeight (M a) m := by
    rw [haM]
    exact hLe m b
  have hSq := (sq_le_sq₀ (originCircleHeight_nonnegative (M b) m)
    (originCircleHeight_nonnegative (M a) m)).mpr hAty
  rw [originCircleHeight_sq_eq hbC,originCircleHeight_sq_eq haC,max_eq_right hmA] at hSq
  have hAt : redCircleAffine (M b) m ≤ redCircleAffine (M a) m := by
    have hcmp := (le_max_right 0 (redCircleAffine (M b) m-m^2)).trans hSq
    exact (sub_le_sub_iff_right _).mp hcmp
  have hxA := red_circle_order_on_interval (M a) (M b) hm hx (fun hSlope hCross => by
    apply (disjoint_left.mp hDis) hCross
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haF,hbF⟩,hSlope⟩,rfl⟩) hAt
  have hCircleLe : originCircleHeight (M b) x ≤ originCircleHeight (M a) x := by
    apply (sq_le_sq₀ (originCircleHeight_nonnegative (M b) x)
      (originCircleHeight_nonnegative (M a) x)).mp
    rw [originCircleHeight_sq_eq hbC,originCircleHeight_sq_eq haC]
    exact max_le_max_left _ (sub_le_sub_right hxA _)
  have hEq : originCircleHeight (M a) x = originRedHeight Γ P x :=
    le_antisymm (hLe x a) (hbX ▸ hCircleLe)
  refine ⟨hEq,?_⟩
  rw [←hEq]
  exact (originCircleHeight_equation (M a) x (hEq ▸ hh.trans (hPositive x hx))).2

open Common WP.V5.Brownian.BC.Geometry in
/-- On a fixed original strict finite surface, every positive window
between consecutive actual circle crossings has a physical red arc. -/
theorem finiteOrigin_actual_redHeight_piecewise_circle_on_window
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (l r h : ℝ) (hh : 0 < h) :
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    ∃ breaks : Finset ℝ, ∀ u v, u < v → Ioo u v ⊆ Icc l r →
      Disjoint (Ioo u v) (↑breaks : Set ℝ) →
      (∀ x ∈ Ioo u v, h < originRedHeight Γ P x) →
      ∃ a : Γ, let M := inFrame P (a : SL(2, ℝ))
        M 1 0 ≠ 0 ∧ ∀ x ∈ Ioo u v, originCircleHeight M x = originRedHeight Γ P x ∧
          (M 1 0*x+M 1 1)^2 + (M 1 0*originRedHeight Γ P x)^2 = 1 := by
  intro Γ P
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  exact actual_origin_redHeight_piecewise_circle_on_window Γ P p hp hForm l r h hh

end WP.V5.Brownian.BC
