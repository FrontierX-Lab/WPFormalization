import Papers.WP.Proof.Geometry.ParabolicOrbitHighWindow
import Papers.WP.Proof.Geometry.HyperbolicDirichletInteriors

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- In the original Poincare metric, a same-height translated center cuts out
exactly the usual vertical half-plane, with the signed shift retained. -/
theorem dist_le_horizontal_shift_iff (z o : ℍ) (q : ℝ) :
    dist z o ≤ dist z (q +ᵥ o) ↔ 2 * q * (z.re - o.re) ≤ q ^ 2 := by
  rw [dist_le_iff_distancePolynomial_nonpos]
  have he : distancePolynomial o (q +ᵥ o) z =
      o.im * (2 * q * (z.re - o.re) - q ^ 2) := by
    simp only [distancePolynomial, UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
    ring
  rw [he]
  have hi : o.im * (2 * q * (z.re - o.re) - q ^ 2) ≤ o.im * 0 ↔
      2 * q * (z.re - o.re) - q ^ 2 ≤ 0 := mul_le_mul_iff_right₀ o.im_pos
  simpa only [mul_zero, sub_nonpos] using hi

/-- The two actual parabolic neighbours already constrain the same actual
Dirichlet cell to a one-period vertical strip in either signed frame. -/
theorem dirichletCell_frame_strip (Γ : Subgroup SL(2, ℝ))
    (P : SL(2, ℝ)) (γ : Γ) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (o z : ℍ) (hz : z ∈ dirichletCell Γ o) :
    |(P⁻¹ • z).re - (P⁻¹ • o).re| ≤ |q| / 2 := by
  have hcomp (n : ℤ) :
      dist (P⁻¹ • z) (P⁻¹ • o) ≤ dist (P⁻¹ • z) ((n : ℝ) * q +ᵥ (P⁻¹ • o)) := by
    have he := framed_orbit_zpow Γ P γ q hform o 1 n
    simp only [mul_one, one_smul] at he
    rw [← he, (isometry_smul ℍ P⁻¹).dist_eq, (isometry_smul ℍ P⁻¹).dist_eq]
    exact hz (γ ^ n)
  have hp := (dist_le_horizontal_shift_iff (P⁻¹ • z) (P⁻¹ • o) q).mp
    (by simpa only [Int.cast_one, one_mul] using hcomp 1)
  have hn := (dist_le_horizontal_shift_iff (P⁻¹ • z) (P⁻¹ • o) (-q)).mp
    (by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using hcomp (-1))
  by_cases hpos : 0 < q
  · rw [abs_of_pos hpos, abs_le]
    constructor <;> nlinarith
  · have hneg : q < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hq
    rw [abs_of_neg hneg, abs_le]
    constructor <;> nlinarith

end WP.Geometry.HyperbolicDirichlet
