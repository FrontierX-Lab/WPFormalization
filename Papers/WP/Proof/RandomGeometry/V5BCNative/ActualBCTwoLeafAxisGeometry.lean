import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafAxisEndpoints
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness
import Papers.WP.Proof.Geometry.SemiIdealGeodesics

/-! The two actual cyclic child products have disjoint Poincaré axes
with the nested semicircles of their computed real ideal points. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

private theorem bc_fixed_endpoints_frame_entries (M : SL(2, ℝ)) (u v : ℝ) (huv : u < v)
    (hu : bcFoldFixedPolynomial M u = 0) (hv : bcFoldFixedPolynomial M v = 0) :
    let F := endpointFrame u v huv
    (F⁻¹ * M * F : SL(2, ℝ)) 0 1 = 0 ∧ (F⁻¹ * M * F : SL(2, ℝ)) 1 0 = 0 := by
  intro F
  have hd : v-u ≠ 0 := sub_ne_zero.mpr huv.ne'
  unfold bcFoldFixedPolynomial at hu hv
  constructor
  · rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,endpointFrame_inv_val]
    norm_num [F,endpointFrame,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    linear_combination -hu
  · rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,endpointFrame_inv_val]
    norm_num [F,endpointFrame,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    field_simp [hd]
    linear_combination hv

private theorem bc_signed_diagonal_of_zero_off_diag (M : SL(2, ℝ))
    (h₀ : M 0 1 = 0) (h₁ : M 1 0 = 0) :
    ∃ L : ℝ, M = diagonal L ∨ M = -(diagonal L) := by
  have hd := M.property
  rw [Matrix.det_fin_two] at hd
  change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at hd
  rw [h₀,h₁,mul_zero,sub_zero] at hd
  have hn : M 0 0 ≠ 0 := by
    intro h
    rw [h,zero_mul] at hd
    exact zero_ne_one hd
  have hD : M 1 1 = (M 0 0)⁻¹ := by
    calc
      M 1 1 = (M 0 0)⁻¹ * (M 0 0 * M 1 1) := by rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
      _ = _ := by rw [hd,mul_one]
  let L := 2 * Real.log |M 0 0|
  have hExp : Real.exp (L / 2) = |M 0 0| := by
    rw [show L / 2 = Real.log |M 0 0| by unfold L; ring,Real.exp_log (abs_pos.mpr hn)]
  refine ⟨L,?_⟩
  rcases lt_or_gt_of_ne hn with hn' | hn'
  · right
    apply Subtype.ext
    change M.val = -(diagonal L).val
    rw [diagonal_val,hExp,abs_of_neg hn']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀,h₁,hD]
  · left
    apply Subtype.ext
    rw [diagonal_val,hExp,abs_of_pos hn']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀,h₁,hD]

/-- The actual minimizing axis is the full semicircle through the two
real ideal fixed points. -/
theorem bc_hyperbolic_axis_range_of_fixed_endpoints (M : SL(2, ℝ))
    (hM : 2 < |Matrix.trace M.val|) (u v : ℝ) (huv : u < v)
    (hu : bcFoldFixedPolynomial M u = 0) (hv : bcFoldFixedPolynomial M v = 0) :
    range (hyperbolicAxis M hM) = {z : ℍ | (z.re-u)*(z.re-v)+z.im^2 = 0} := by
  let F := endpointFrame u v huv
  let N := F⁻¹ * M * F
  obtain ⟨h₀,h₁⟩ := bc_fixed_endpoints_frame_entries M u v huv hu hv
  obtain ⟨L,hL⟩ := bc_signed_diagonal_of_zero_off_diag N h₀ h₁
  have hBack : M = F * N * F⁻¹ := by unfold N; group
  have hNorm : M = F * diagonal L * F⁻¹ ∨ M = -(F * diagonal L * F⁻¹) := by
    rcases hL with hL | hL
    · exact Or.inl (hBack.trans (by rw [hL]))
    · right
      rw [hBack,hL,mul_neg,neg_mul]
  have hLen : translationLength M = |L| := by
    rcases hNorm with h | h
    · rw [h,translationLength_conjugate_diagonal]
    · rw [h,translationLength_neg,translationLength_conjugate_diagonal]
  have hNonzero : L ≠ 0 := by
    have h := translationLength_pos M hM
    rwa [hLen,abs_pos] at h
  ext z
  rw [← hyperbolic_minimum_iff M hM z,hLen]
  have hDist : dist z (M • z) = dist ((F⁻¹) • z) (diagonal L • ((F⁻¹) • z)) := by
    rcases hNorm with h | h
    · rw [h,conjugate_displacement]
    · rw [h,neg_smul,conjugate_displacement]
  rw [hDist,diagonal_minimum_iff L hNonzero,Uniqueness.mem_range_axis_iff]
  exact endpointFrame_inv_re_eq_zero_iff u v huv z

private theorem bc_poincare_semicircles_disjoint_of_nested_endpoints
    {a b u v : ℝ} (hau : a < u) (huv : u < v) (hvb : v < b) :
    Disjoint {z : ℍ | (z.re-u)*(z.re-v)+z.im^2 = 0}
      {z : ℍ | (z.re-a)*(z.re-b)+z.im^2 = 0} := by
  apply disjoint_left.mpr
  intro z hInner hOuter
  change (z.re-u)*(z.re-v)+z.im^2 = 0 at hInner
  change (z.re-a)*(z.re-b)+z.im^2 = 0 at hOuter
  have hprod : 0 < (z.re-u)*(v-z.re) := by nlinarith only [hInner,sq_pos_of_pos z.im_pos]
  obtain ⟨h₀,h₁⟩ := mul_pos_iff.mp hprod |>.resolve_right (by
    intro h
    have h₀ : z.re < u := by linarith [h.1]
    have h₁ : v < z.re := by linarith [h.2]
    exact (lt_irrefl _) (huv.trans (h₁.trans h₀)))
  have h : (z.re-u)*(v-z.re) < (z.re-a)*(b-z.re) := by
    calc
      _ < (z.re-a)*(v-z.re) := mul_lt_mul_of_pos_right (by linarith) h₁
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  nlinarith only [h,hInner,hOuter]

/-- The two exact axes are disjoint in the common cubic frame. -/
theorem bc_two_leaf_child_product_axes_disjoint (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    ∀ (hAB : 2 < |Matrix.trace (A*B : SL(2, ℝ)).val|)
      (hBA : 2 < |Matrix.trace (B*A : SL(2, ℝ)).val|),
      Disjoint (range (hyperbolicAxis (A*B) hAB)) (range (hyperbolicAxis (B*A) hBA)) := by
  intro A B hAB hBA
  obtain ⟨u,hu,v,hv,hU,hV⟩ := bc_child_fold_product_fixed_endpoints x y hx hy
  obtain ⟨a,ha,b,hb,hA,hB⟩ := bc_swapped_child_fold_product_fixed_endpoints x y hx hy
  have huv : u < v := by linarith [hu.2,hv.1]
  have hab : a < b := by linarith [ha,hb]
  rw [bc_hyperbolic_axis_range_of_fixed_endpoints _ hAB u v huv hU hV,
    bc_hyperbolic_axis_range_of_fixed_endpoints _ hBA a b hab hA hB]
  exact bc_poincare_semicircles_disjoint_of_nested_endpoints
    (ha.trans hu.1) huv (hv.2.trans hb)

end WP.V5.Brownian.BC.FiniteForestGeometry
