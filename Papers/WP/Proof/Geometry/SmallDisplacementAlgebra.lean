import Papers.WP.Proof.Geometry.SmallDiagonalDiscrete

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis

/-- The squared symmetric traceless component in the actual `i` frame. -/
def symmetricSize (A : SL(2, ℝ)) : ℝ :=
  ((A 0 0 - A 1 1) / 2)^2 + ((A 0 1 + A 1 0) / 2)^2

theorem symmetricSize_nonneg (A : SL(2, ℝ)) : 0 ≤ symmetricSize A := by
  dsimp [symmetricSize]
  positivity

theorem rotation_sq_le_symmetricSize (A : SL(2, ℝ))
    (ht : 2 ≤ |Matrix.trace A.val|) : ((A 0 1 - A 1 0) / 2)^2 ≤ symmetricSize A := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at ht
  have hh : 4 ≤ (A 0 0 + A 1 1)^2 := by
    nlinarith [sq_abs (A 0 0 + A 1 1)]
  dsimp [symmetricSize]
  nlinarith

/-- Exact determinant identity for the actual group commutator. -/
theorem trace_commutator_sub_two (A B : SL(2, ℝ)) :
    Matrix.trace (A * B * A⁻¹ * B⁻¹).val - 2 = -(A.val * B.val - B.val * A.val).det := by
  calc
    _ = -(A.val * B.val - B.val * A.val).det + 2 * (A.val.det * B.val.det - 1) := by
      change Matrix.trace (A.val * B.val * Matrix.adjugate A.val * Matrix.adjugate B.val) - 2 = _
      simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      dsimp
      ring
    _ = _ := by rw [A.property, B.property]; ring

private theorem cross_product_bound (x y r X Y R : ℝ)
    (hr : r^2 ≤ x^2 + y^2) (hR : R^2 ≤ X^2 + Y^2) :
    |4 * ((x * R - r * X)^2 + (r * Y - y * R)^2 - (x * Y - y * X)^2)| ≤
      16 * (x^2+y^2) * (X^2+Y^2) := by
  have hp : (x * Y - y * X)^2 ≤ (x^2+y^2) * (X^2+Y^2) := by
    nlinarith [sq_nonneg (x*X+y*Y)]
  have hq : (x * R - r * X)^2 ≤ 2*x^2*R^2 + 2*r^2*X^2 := by
    nlinarith [sq_nonneg (x*R+r*X)]
  have hs : (r * Y - y * R)^2 ≤ 2*r^2*Y^2 + 2*y^2*R^2 := by
    nlinarith [sq_nonneg (r*Y+y*R)]
  have ha := mul_le_mul_of_nonneg_right hr (show 0 ≤ X^2+Y^2 by positivity)
  have hb := mul_le_mul_of_nonneg_left hR (show 0 ≤ x^2+y^2 by positivity)
  have hsize : 0 ≤ (x^2+y^2) * (X^2+Y^2) := by positivity
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (x*R-r*X), sq_nonneg (r*Y-y*R)]
  · nlinarith [sq_nonneg (x*Y-y*X)]

/-- Uniform trace-commutator control from the two actual based displacement
sizes. The nonelliptic trace conditions will be derived from the free action. -/
theorem trace_commutator_bound (A B : SL(2, ℝ))
    (hA : 2 ≤ |Matrix.trace A.val|) (hB : 2 ≤ |Matrix.trace B.val|) :
    |Matrix.trace (A * B * A⁻¹ * B⁻¹).val - 2| ≤
      16 * symmetricSize A * symmetricSize B := by
  have h := cross_product_bound
    ((A 0 0-A 1 1)/2) ((A 0 1+A 1 0)/2) ((A 0 1-A 1 0)/2)
    ((B 0 0-B 1 1)/2) ((B 0 1+B 1 0)/2) ((B 0 1-B 1 0)/2)
    (rotation_sq_le_symmetricSize A hA) (rotation_sq_le_symmetricSize B hB)
  rw [trace_commutator_sub_two]
  convert h using 1
  · congr 1
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rfl

/-- A certified numerical bound at the ORIGINAL half-unit displacement. -/
theorem cosh_half_lt : Real.cosh (1/2 : ℝ) < 17/15 := by
  have hc := Real.cosh_le_exp_half_sq (1/2 : ℝ)
  have he := Real.exp_bound' (x := (1/8 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he hc ⊢
  linarith

end WP.Geometry.HyperbolicMargulis
