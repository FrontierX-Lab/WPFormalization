import Papers.WP.Proof.Geometry.DirichletCuspStrip
import Papers.WP.Proof.Geometry.PrimitiveTailFrontier
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry

/-! A metric segment in a cusp strip cannot pass arbitrarily high above both ends. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Filter

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
local notation "SL₂" => SL(2, ℝ)

theorem before {x z : ℍ} {R : ℝ} (hr : 0 < R) (hz : R ≤ dist x z) :
    ∃ y : ℍ, dist x y = R ∧ dist x y + dist y z = dist x z := by
  obtain ⟨f,hf,⟨a,rfl⟩,⟨b,rfl⟩,_⟩ := kleinSegment_isometric_line x z
  rw [hf.dist_eq,Real.dist_eq] at hz
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hz
    refine ⟨f (a + R),?_⟩
    simp only [hf.dist_eq,Real.dist_eq,abs_of_nonpos (show a - (a + R) ≤ 0 by linarith),
      abs_of_nonpos (show (a + R) - b ≤ 0 by linarith),abs_of_nonpos (sub_nonpos.mpr hab)]
    constructor <;> linarith
  · rw [abs_of_pos (by linarith : 0 < a - b)] at hz
    refine ⟨f (a - R),?_⟩
    simp only [hf.dist_eq,Real.dist_eq,abs_of_nonneg (show 0 ≤ a - (a - R) by linarith),
      abs_of_nonneg (show 0 ≤ (a - R) - b by linarith),abs_of_pos (show 0 < a - b by linarith)]
    constructor <;> linarith

theorem height (x y z : ℍ) (h : dist x y + dist y z = dist x z) :
    y.im ^ 2 ≤ 2 * ((x.re - z.re) ^ 2 + x.im ^ 2 + z.im ^ 2) := by
  have hs (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
    simpa using Real.sinh_strictMono.monotone ht
  have hb : Real.cosh (dist x y) * Real.cosh (dist y z) ≤ Real.cosh (dist x z) := by
    rw [← h,Real.cosh_add]
    exact le_add_of_nonneg_right (mul_nonneg (hs _ dist_nonneg) (hs _ dist_nonneg))
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at hb
  have h₁ : y.im ^ 2 ≤ (x.re-y.re)^2+x.im^2+y.im^2 := by nlinarith
  have h₂ : y.im ^ 2 ≤ (y.re-z.re)^2+y.im^2+z.im^2 := by nlinarith
  have hc := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h₂ (show 0 ≤ 2*y.im*z.im by positivity))
    (show 0 ≤ y.im ^ 2/(2*x.im*y.im) by positivity)
  have hd := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h₁ (show 0 ≤ 2*x.im*y.im by positivity))
    (show 0 ≤ ((y.re-z.re)^2+y.im^2+z.im^2)/(2*y.im*z.im) by positivity)
  have he := hc.trans (hd.trans hb)
  field_simp at he
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
