import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginLiftOrbit
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualChamberCover

/-! A homeomorphism between the closed fundamental chambers of the
original and opened leaf. In the coordinate w = -1/z the moving edge
is vertical. A horizontal stretch supported in a thin strip beside
that edge fixes all the other sides pointwise. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private def railFraction (a x : ℝ) : ℝ := max 0 (min 1 ((x + a)/a))

private theorem rail_fraction_low {a x : ℝ} (ha : 0 < a) (hx : x ≤ -a) :
    railFraction a x = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le))

private theorem rail_fraction_high {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    railFraction a x = 1 := by
  have h : 1 ≤ (x+a)/a := (one_le_div ha).mpr (by linarith)
  rw [railFraction,min_eq_left h,max_eq_right zero_le_one]

private theorem rail_fraction_mid {a x : ℝ} (ha : 0 < a) (hl : -a ≤ x) (hr : x ≤ 0) :
    railFraction a x = (x+a)/a := by
  have h : 0 ≤ (x+a)/a := div_nonneg (by linarith) ha.le
  rw [railFraction,min_eq_right ((div_le_one ha).mpr (by linarith)),max_eq_right h]

private theorem rail_fraction_forward {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (x : ℝ) :
    railFraction (a+d) (d*railFraction a x+x-d) = railFraction a x := by
  have hp := add_pos_of_pos_of_nonneg ha hd
  rcases le_total x (-a) with h|h
  · rw [rail_fraction_low ha h,
        rail_fraction_low hp (x := d*0+x-d) (by linarith)]
  rcases le_total 0 x with k|k
  · rw [rail_fraction_high ha k,
        rail_fraction_high hp (x := d*1+x-d) (by linarith)]
  have h0 : 0 ≤ railFraction a x := le_max_left _ _
  have h1 : railFraction a x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [rail_fraction_mid hp (x := d*railFraction a x+x-d) (by nlinarith) (by nlinarith),
    rail_fraction_mid ha h k]
  field_simp
  ring

private theorem rail_fraction_backward {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (y : ℝ) :
    railFraction a (-(d*railFraction (a+d) (y-d))+y) = railFraction (a+d) (y-d) := by
  have hp := add_pos_of_pos_of_nonneg ha hd
  rcases le_total y (-a) with h|h
  · rw [rail_fraction_low hp (show y-d ≤ -(a+d) by linarith),
      rail_fraction_low ha (x := -(d*0)+y) (by linarith)]
  rcases le_total d y with k|k
  · rw [rail_fraction_high hp (show 0 ≤ y-d by linarith),
      rail_fraction_high ha (x := -(d*1)+y) (by linarith)]
  have he : -(d*railFraction (a+d) (y-d))+y = a*(y-d)/(a+d) := by
    rw [rail_fraction_mid hp (x := y-d) (by linarith) (by linarith)]
    field_simp
    ring
  rw [he,rail_fraction_mid ha (x := a*(y-d)/(a+d)) ((le_div_iff₀ hp).mpr (by nlinarith))
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)) hp.le),
    rail_fraction_mid hp (x := y-d) (by linarith) (by linarith)]
  field_simp

private def railWidth (z : ℍ) : ℝ := min 1 (z.im^2)

private theorem rail_width_pos (z : ℍ) : 0 < railWidth z :=
  lt_min zero_lt_one (sq_pos_of_pos z.im_pos)

private theorem continuous_rail_width : Continuous railWidth :=
  continuous_const.min (UpperHalfPlane.continuous_im.pow 2)

private theorem continuous_rail_fraction {a x : ℍ → ℝ} (ha : Continuous a) (hx : Continuous x)
    (hp : ∀ z, 0 < a z) : Continuous fun z => railFraction (a z) (x z) :=
  continuous_const.max (continuous_const.min ((hx.add ha).div ha (fun z => (hp z).ne')))

private theorem continuous_rail_move {a : ℍ → ℝ} (ha : Continuous a) :
    Continuous fun z : ℍ => a z +ᵥ z := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  exact (Complex.continuous_ofReal.comp ha).add UpperHalfPlane.continuous_coe

private def railStretch (d : ℝ) (hd : 0 ≤ d) : ℍ ≃ₜ ℍ where
  toFun z := d*railFraction (railWidth z) z.re +ᵥ z
  invFun z := -(d*railFraction (railWidth z+d) (z.re-d)) +ᵥ z
  left_inv z := by
    have hw : 0 < min 1 (z.im ^ 2) := rail_width_pos z
    simp only [railWidth,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re]
    rw [rail_fraction_forward hw hd,← add_vadd,neg_add_cancel,zero_vadd]
  right_inv z := by
    have hw : 0 < min 1 (z.im ^ 2) := rail_width_pos z
    simp only [railWidth,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re]
    rw [rail_fraction_backward hw hd,← add_vadd,add_neg_cancel,zero_vadd]
  continuous_toFun := continuous_rail_move (continuous_const.mul
    (continuous_rail_fraction continuous_rail_width UpperHalfPlane.continuous_re rail_width_pos))
  continuous_invFun := continuous_rail_move (continuous_const.mul
    (continuous_rail_fraction (continuous_rail_width.add continuous_const)
      (UpperHalfPlane.continuous_re.sub continuous_const)
      (fun z => add_pos_of_pos_of_nonneg (rail_width_pos z) hd))).neg

/-- Stretch the chamber on the original upper half-plane, in the inverse
coordinate at the origin end. -/
def openingRootShear (d : ℝ) (hd : 0 ≤ d) : ℍ ≃ₜ ℍ :=
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul oldOpeningOriginFrame
  (e.trans (railStretch d hd)).trans e.symm

private theorem origin_frame_formula (z : ℍ) :
    (oldOpeningOriginFrame • z).re = -z.re/(z.re^2+z.im^2) ∧
    (oldOpeningOriginFrame • z).im = z.im/(z.re^2+z.im^2) := by
  have h : ((oldOpeningOriginFrame • z : ℍ) : ℂ) = -(1 : ℂ)/(z : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [oldOpeningOriginFrame]
  have hSq : Complex.normSq (z : ℂ) = z.re^2+z.im^2 := by
    rw [Complex.normSq_apply,pow_two,pow_two]
    rfl
  change ((oldOpeningOriginFrame • z : ℍ) : ℂ).re = -z.re / (z.re ^ 2 + z.im ^ 2) ∧
    ((oldOpeningOriginFrame • z : ℍ) : ℂ).im = z.im / (z.re ^ 2 + z.im ^ 2)
  rw [h,Complex.div_re,Complex.div_im,hSq]
  simp
  ring

private theorem opening_root_shear_origin_frame {d : ℝ} (hd : 0 ≤ d) (z : ℍ) :
    let w := oldOpeningOriginFrame • z
    oldOpeningOriginFrame • openingRootShear d hd z =
      d*railFraction (railWidth w) w.re +ᵥ w := by
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul oldOpeningOriginFrame
  exact e.apply_symm_apply (railStretch d hd (e z))

/-- The whole nonroot half-disk and the right exterior stay fixed. -/
theorem opening_root_shear_fixed {d : ℝ} (hd : 0 ≤ d) {z : ℍ}
    (hz : z.re ^ 2 + z.im ^ 2 ≤ z.re ∨ 1 ≤ z.re) :
    openingRootShear d hd z = z := by
  have hp := z.im_pos
  have hS : 0 < z.re^2 + z.im^2 := by positivity
  have h : (oldOpeningOriginFrame • z).re ≤ -railWidth (oldOpeningOriginFrame • z) := by
    obtain ⟨hr,hi⟩ := origin_frame_formula z
    rw [railWidth,hr,hi]
    rcases hz with h|h
    · exact le_trans ((div_le_iff₀ hS).mpr (by linarith)) (neg_le_neg (min_le_left _ _))
    · refine le_trans ?_ (neg_le_neg (min_le_right _ _))
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h hS.le,sq_nonneg z.re]
  apply MulAction.injective oldOpeningOriginFrame
  dsimp only
  rw [opening_root_shear_origin_frame,rail_fraction_low (rail_width_pos _) h,mul_zero,zero_vadd]

/-- The moved left rail is paired to the very same right-rail point. -/
theorem opening_root_shear_left {d : ℝ} (hd : 0 ≤ d) {z : ℍ} (hz : z.re = 0) :
    openingMatrix d • openingRootShear d hd z = openingMatrix 0 • z := by
  have h : 0 ≤ (oldOpeningOriginFrame • z).re := by
    rw [(origin_frame_formula z).1,hz,neg_zero,zero_div]
  have hU : oldOpeningOriginFrame • openingRootShear d hd z =
      unipotent d • (oldOpeningOriginFrame • z) := by
    rw [opening_root_shear_origin_frame,rail_fraction_high (rail_width_pos _) h,mul_one,
      unipotent_smul]
  let B : SL(2,ℝ) := ⟨!![1,0;-d,1],by simp [Matrix.det_fin_two]⟩
  have hB : oldOpeningOriginFrame * B = unipotent d * oldOpeningOriginFrame := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,oldOpeningOriginFrame,unipotent,Matrix.mul_apply,Fin.sum_univ_two]
  have hC : openingMatrix d * B = openingMatrix 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,openingMatrix,Matrix.mul_apply,Fin.sum_univ_two]
  have he : openingRootShear d hd z = B • z := by
    apply MulAction.injective oldOpeningOriginFrame
    dsimp only
    rw [hU,←mul_smul,←mul_smul,hB]
  rw [he,←mul_smul,hC]


private theorem left_exterior_frame (d : ℝ) (z : ℍ) :
    d * (z.re ^ 2 + z.im ^ 2) + z.re < 0 ↔ d < (oldOpeningOriginFrame • z).re := by
  have hi := z.im_pos
  have hS : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  rw [(origin_frame_formula z).1,lt_div_iff₀ hS]
  constructor <;> intro h <;> linarith

private theorem rail_fraction_side {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (x : ℝ) :
    d < d * railFraction a x + x ↔ 0 < x := by
  constructor
  · have h1 : railFraction a x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    intro h
    linarith [mul_le_mul_of_nonneg_left h1 hd]
  · intro h
    rw [rail_fraction_high ha h.le,mul_one]
    exact lt_add_of_pos_right _ h

private theorem root_shear_invariant_set {d : ℝ} (hd : 0 ≤ d) (z : ℍ)
    (U : Set ℍ) (hU : ∀ w ∈ U, openingRootShear d hd w = w) :
    openingRootShear d hd z ∈ U ↔ z ∈ U := by
  constructor
  · intro hz
    rwa [(openingRootShear d hd).injective (hU _ hz)] at hz
  · intro hz
    rwa [hU z hz]

/-- The stretch matches the exterior across each individual labelled side. -/
theorem opening_root_shear_exterior {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) (z : ℍ) (v : OpeningFoldIndex t) (s : Bool) :
    openingRootShear d hd z ∈ openingFoldExterior D d v s ↔
      z ∈ openingFoldExterior D 0 v s := by
  classical
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv,openingFoldExterior,ite_eq_left hv]
    cases s
    · let y := openingRootShear d hd z
      change d * (y.re ^ 2 + y.im ^ 2) + y.re < 0 ↔
        0 * (z.re ^ 2 + z.im ^ 2) + z.re < 0
      rw [left_exterior_frame,left_exterior_frame]
      dsimp only [y]
      rw [opening_root_shear_origin_frame,UpperHalfPlane.vadd_re]
      exact rail_fraction_side (rail_width_pos _) hd _
    · exact root_shear_invariant_set hd z {w : ℍ | 1 < w.re}
        (fun w hw => opening_root_shear_fixed hd (.inr (le_of_lt hw)))
  · have he : openingFoldExterior D d v s = openingFoldExterior D 0 v s := by
      rw [openingFoldExterior,ite_eq_right hv,openingFoldExterior,ite_eq_right hv]
    rw [he]
    apply root_shear_invariant_set
    exact fun _ hw => opening_root_shear_fixed hd
      (.inl (opening_other_exterior_under_old_root D 0 hv s hw).1.le)

/-- In particular the original closed domain maps onto the positive domain. -/
theorem opening_root_shear_chamber {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) (z : ℍ) :
    openingRootShear d hd z ∈ openingPhysicalChamber D d ↔
      z ∈ openingPhysicalChamber D 0 := by
  simp only [mem_openingPhysicalChamber_iff,opening_root_shear_exterior D hd]

end WP.V5.Brownian.BC.OpeningHead
