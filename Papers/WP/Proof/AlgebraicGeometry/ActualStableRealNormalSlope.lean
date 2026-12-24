import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalIdentity

/-! The signed transverse coordinate at a wall decreases strictly along every ray in its shadow. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

def slope (z : ℍ) := z.re / z.im

theorem slope_formula (A : SL(2, ℝ)) (z : ℍ) : slope (A • z) = numerator A z / z.im := by
  have hi : (A • z).im = z.im / ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) := by
    simp only [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
      Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
    simp [UpperHalfPlane.denom, Complex.normSq_apply, sq]
  have h : (A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2 ≠ 0 := by
    intro he
    rw [he, div_zero] at hi
    exact (A • z).im_ne_zero hi
  rw [slope, WP.Geometry.HyperbolicGaussBonnet.specialLinear_smul_re, hi,
    div_div_div_cancel_right₀ h, numerator, polynomial]
  ring

theorem slope_path (A : SL(2, ℝ)) (s t : ℝ) :
    slope (A • fermiPoint t s) * Real.exp s =
      polynomial A (Real.exp s) * Real.sinh t +
        numerator A (fermiPoint 0 s) * Real.exp (-t) := by
  rw [slope_formula, ← numerator_fermi, show (fermiPoint t s).im =
    Real.exp s / Real.cosh t from rfl]
  field_simp

theorem slope_stabilizer [IsCancelSMul G ℍ] (g : G) (hg : move hG g i = i) (z : ℍ) :
    slope ((wallFrame U o ho i)⁻¹ • (g • z)) = slope ((wallFrame U o ho i)⁻¹ • z) := by
  let P := wallFrame U o ho i
  obtain ⟨r, hr⟩ := shift_of_line_preserved G _ (isometry_conjugateAxis P) g (fun t => by
    have he : (g : SL(2, ℝ)) • conjugateAxis P t ∈ (move hG g i).val :=
      ⟨_, start_mem o ho i t, rfl⟩
    rw [hg, ← (wallFrame_spec U o ho i).1] at he
    exact he)
  have he := (axis_matrix_shift o ho i _ _ hr).applied (P⁻¹ • z)
  change ((P⁻¹ * (g : SL(2, ℝ)) * P) • (P⁻¹ • z)) = _ at he
  rw [mul_smul, smul_inv_smul, mul_smul] at he
  change slope (P⁻¹ • ((g : SL(2, ℝ)) • z)) = slope (P⁻¹ • z)
  rw [he, slope, diagonal_smul, UpperHalfPlane.pos_real_re, UpperHalfPlane.pos_real_im,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  rfl

theorem slope_strict (hc : IsClosed U) (hv : GeodesicallyConvex U)
    {s : ℝ} (j : BoundaryWall U) (hs : s ∈ shadow o ho i j) :
    StrictAnti fun t => slope ((wallFrame U o ho j)⁻¹ • ray o ho i s t) := by
  let A := (wallFrame U o ho j)⁻¹ * wallFrame U o ho i
  change polynomial A (Real.exp s) < 0 at hs
  have hh : 0 ≤ (A • fermiPoint 0 s).re := by
    rw [show A = _ * _ from rfl, mul_smul]
    exact wall_inside_nonneg U hv o ho j _ (hc.frontier_subset
      (i.property.choose_spec.2 (ray_begin o ho i s)))
  have hp : 0 ≤ numerator A (fermiPoint 0 s) := test _ _ hh
  intro t v htv
  simp only [ray, ← mul_smul]
  apply lt_of_mul_lt_mul_right _ (Real.exp_pos s).le
  rw [slope_path, slope_path]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_neg_left (Real.sinh_lt_sinh.mpr htv) hs)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg htv.le)) hp)

end WP.Geometry.HyperbolicGaps.Normal
