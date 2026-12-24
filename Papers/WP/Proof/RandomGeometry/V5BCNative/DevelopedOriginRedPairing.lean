import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedFrontier

/-! Actual side pairing of the red frontier in the physical origin frame. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

private theorem re_deck_smul_of_height_tie (M : SL(2, ℝ)) (z : ℍ)
    (hc : M 1 0 ≠ 0) (hTie : (M • z).im = z.im) :
    (M • z).re = (M 0 0 - M 1 1) / M 1 0 - z.re := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ M
  have hG : (G • z).im = z.im := hTie
  have hDen : Complex.normSq (UpperHalfPlane.denom G z) ≠ 0 :=
    (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero G z)).ne'
  rw [UpperHalfPlane.im_smul_eq_div_normSq] at hG
  change |M.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom G z) = z.im at hG
  rw [M.property,abs_one,one_mul,div_eq_iff hDen] at hG
  have hDenOne : Complex.normSq (UpperHalfPlane.denom G z) = 1 :=
    mul_left_cancel₀ z.im_pos.ne' (by simpa only [mul_one] using hG.symm)
  have hPoly : (M 1 0*z.re + M 1 1)^2 + (M 1 0*z.im)^2 = 1 := by
    change Complex.normSq ((M 1 0 : ℂ) * (z : ℂ) + M 1 1) = 1 at hDenOne
    simpa [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two] using hDenOne
  have hDet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using M.property
  have hNumerator : (UpperHalfPlane.num G z).re = M 0 0 * z.re + M 0 1 := by
    change ((M 0 0 : ℂ) * (z : ℂ) + M 0 1).re = _
    simp [Complex.mul_re]
  have hNumeratorIm : (UpperHalfPlane.num G z).im = M 0 0 * z.im := by
    change ((M 0 0 : ℂ) * (z : ℂ) + M 0 1).im = _
    simp [Complex.mul_im]
  have hDenominator : (UpperHalfPlane.denom G z).re = M 1 0 * z.re + M 1 1 := by
    change ((M 1 0 : ℂ) * (z : ℂ) + M 1 1).re = _
    simp [Complex.mul_re]
  have hDenominatorIm : (UpperHalfPlane.denom G z).im = M 1 0 * z.im := by
    change ((M 1 0 : ℂ) * (z : ℂ) + M 1 1).im = _
    simp [Complex.mul_im]
  change (G • z).re = _
  simp only [UpperHalfPlane.re_smul,Complex.div_re,hDenOne,div_one,
    hNumerator,hNumeratorIm,hDenominator,hDenominatorIm]
  apply (mul_right_cancel₀ hc)
  rw [sub_mul,div_mul_cancel₀ _ hc]
  calc
    ((M 0 0 * z.re + M 0 1) * (M 1 0 * z.re + M 1 1) +
        M 0 0 * z.im * (M 1 0 * z.im)) * M 1 0 =
        M 0 0 * ((M 1 0*z.re + M 1 1)^2 + (M 1 0*z.im)^2) -
          (M 1 0*z.re + M 1 1) * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
    _ = _ := by rw [hPoly, hDet]; ring

private theorem framed_mul (P : SL(2, ℝ)) (a b : SL(2, ℝ)) :
    inFrame P (a*b) = inFrame P a * inFrame P b := by
  unfold inFrame
  group

private theorem framed_inv (P : SL(2, ℝ)) (a : SL(2, ℝ)) :
    inFrame P a⁻¹ = (inFrame P a)⁻¹ := by
  unfold inFrame
  group

open Common WP.V5.Brownian.BC.Geometry in
/-- Any nonstabilizing deck tie on the original finite height cell pairs
two actual red points over the same quotient point. The paired horizontal
coordinate is the geometric reflection given by this deck matrix. -/
theorem finiteOrigin_actual_red_frontier_pairing
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (z : ℍ) :
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    ∀ a : Γ, let M := inFrame P (a : SL(2,ℝ))
      z ∈ originHeightCell Γ P → M 1 0 ≠ 0 → (M • z).im = z.im →
        z ∈ frontier (originHeightCell Γ P) ∧
        M • z ∈ frontier (originHeightCell Γ P) ∧
        (M • z).re = (M 0 0 - M 1 1) / M 1 0 - z.re ∧
        OrbitSurface.projection Γ (P • (M • z)) = OrbitSurface.projection Γ (P • z) := by
  intro Γ P a M hz hc hTie
  have hFront := finiteOrigin_actual_red_frontier_iff_deck_tie t R
  have hCell : M • z ∈ originHeightCell Γ P := by
    intro b
    have hComp := hz (b*a)
    change (inFrame P ((b : SL(2,ℝ)) * (a : SL(2,ℝ))) • z).im ≤ z.im at hComp
    rw [framed_mul,mul_smul] at hComp
    exact hTie.symm ▸ hComp
  have hInv : inFrame P ((a⁻¹ : Γ) : SL(2,ℝ)) = M⁻¹ := by
    rw [Subgroup.coe_inv,framed_inv]
  have hcInv : (M⁻¹) 1 0 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    change -M 1 0 ≠ 0
    exact neg_ne_zero.mpr hc
  refine ⟨(hFront z).mpr ⟨hz,a,hc,hTie⟩,(hFront (M • z)).mpr ⟨hCell,?_⟩,
    re_deck_smul_of_height_tie M z hc hTie,?_⟩
  · refine ⟨a⁻¹,?_⟩
    dsimp only
    rw [hInv,inv_smul_smul]
    exact ⟨hcInv,hTie.symm⟩
  · have hAct : P • (M • z) = a • (P • z) := by
      change P • ((P⁻¹ * (a : SL(2,ℝ)) * P) • z) = (a : SL(2,ℝ)) • (P • z)
      rw [mul_smul,mul_smul,smul_inv_smul]
    rw [hAct,OrbitSurface.projection_smul]

open Common WP.V5.Brownian.BC.Geometry in
/-- The two original projected pieces of a red arc agree exactly on
reversed closed abscissa windows, including their endpoints. -/
theorem finiteOrigin_actual_red_frontier_glue_windows
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (u v : ℝ) :
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    ∀ a : Γ, let M := inFrame P (a : SL(2, ℝ))
      let k := (M 0 0 - M 1 1) / M 1 0
      let π (z : ℍ) := OrbitSurface.projection Γ (P • z)
      M 1 0 ≠ 0 →
        π '' {z : ℍ | z ∈ originHeightCell Γ P ∧ (M • z).im = z.im ∧ z.re ∈ Icc u v} =
        π '' {z : ℍ | z ∈ originHeightCell Γ P ∧ (M⁻¹ • z).im = z.im ∧
          z.re ∈ Icc (k-v) (k-u)} := by
  intro Γ P a M k π hc
  have hInv : inFrame P ((a⁻¹ : Γ) : SL(2, ℝ)) = M⁻¹ := by
    rw [Subgroup.coe_inv,framed_inv]
  have hcInv : (M⁻¹) 1 0 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    change -M 1 0 ≠ 0
    exact neg_ne_zero.mpr hc
  have hRev : ((M⁻¹) 0 0 - (M⁻¹) 1 1) / (M⁻¹) 1 0 = k := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    change (M 1 1 - M 0 0) / (-M 1 0) = (M 0 0 - M 1 1) / M 1 0
    field_simp [hc]
    ring
  have hFront := finiteOrigin_actual_red_frontier_iff_deck_tie t R
  ext q
  constructor
  · rintro ⟨z,⟨hz,hzTie,hzRe⟩,rfl⟩
    obtain ⟨_,hF,hRe,hEq⟩ := finiteOrigin_actual_red_frontier_pairing t R z a hz hc hzTie
    refine ⟨M • z,⟨((hFront _).mp hF).1,?_,?_⟩,hEq⟩
    · rw [inv_smul_smul]
      exact hzTie.symm
    · change (M • z).re = k - z.re at hRe
      rw [hRe]
      exact ⟨by linarith [hzRe.2],by linarith [hzRe.1]⟩
  · rintro ⟨z,⟨hz,hzTie,hzRe⟩,rfl⟩
    have hPair := finiteOrigin_actual_red_frontier_pairing t R z (a⁻¹)
    dsimp only at hPair
    rw [hInv] at hPair
    obtain ⟨_,hF,hRe,hEq⟩ := hPair hz hcInv hzTie
    rw [hRev] at hRe
    refine ⟨M⁻¹ • z,⟨((hFront _).mp hF).1,?_,?_⟩,hEq⟩
    · rw [smul_inv_smul]
      exact hzTie.symm
    · rw [hRe]
      exact ⟨by linarith [hzRe.2],by linarith [hzRe.1]⟩

end WP.V5.Brownian.BC
