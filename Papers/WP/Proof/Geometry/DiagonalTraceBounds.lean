import Papers.WP.Proof.Geometry.BasedDisplacement

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis

private theorem positive_diagonal_factor_bound (u v : ℝ) (hu : 0 < u)
    (hprod : u*v=1) (hord : v ≤ u) (hsmall : (u-v)^2 ≤ 4/15) :
    u * (u-v) ≤ 2/3 := by
  let x := u*(u-v)
  have hx : 0 ≤ x := mul_nonneg hu.le (sub_nonneg.mpr hord)
  have he : x^2 = (x+1)*(u-v)^2 := by
    have hi : x^2 - (x+1)*(u-v)^2 = (u*v-1)*(u-v)^2 := by dsimp [x]; ring
    rw [hprod] at hi
    nlinarith
  have hi := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ x+1 by linarith)
  rw [← he] at hi
  change x ≤ 2/3
  by_contra hn
  have hm : 0 < (x-2/3)*(x+2/5) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem max_diagonal_factor_bound (a d : ℝ) (hprod : a*d=1)
    (hsmall : (a-d)^2 ≤ 4/15) : max |a| |d| * |a-d| ≤ 2/3 := by
  have hpositive (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
      (hprod : u*v=1) (hsmall : (u-v)^2 ≤ 4/15) :
      max |u| |v| * |u-v| ≤ 2/3 := by
    rw [abs_of_pos hu, abs_of_pos hv]
    rcases le_total v u with h | h
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      exact positive_diagonal_factor_bound u v hu hprod h hsmall
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      have hs : (v-u)^2 ≤ 4/15 := by nlinarith
      have hp : v*u=1 := by nlinarith
      have := positive_diagonal_factor_bound v u hv hp h hs
      nlinarith
  have hp : 0 < a*d := by rw [hprod]; norm_num
  rcases mul_pos_iff.mp hp with h | h
  · exact hpositive a d h.1 h.2 hprod hsmall
  · have hp' : (-a)*(-d)=1 := by nlinarith
    have hs : (-a - -d)^2 ≤ 4/15 := by nlinarith
    have h := hpositive (-a) (-d) (by linarith [h.1]) (by linarith [h.2]) hp' hs
    simpa only [abs_neg, neg_sub_neg, abs_sub_comm d a] using h

theorem diagonal_trace_commutator (A B : SL(2, ℝ))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0) :
    Matrix.trace (A * B * A⁻¹ * B⁻¹).val - 2 =
      -(B 0 1 * B 1 0) * (A 0 0 - A 1 1)^2 := by
  rw [trace_commutator_sub_two]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hb, hc]
  ring

/-- Small trace defect gives exactly the two contraction bounds already
used in the genuine discrete-group argument. -/
theorem diagonal_contraction_of_trace_bounds (A B : SL(2, ℝ))
    (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (htrace : (Matrix.trace A.val)^2 - 4 ≤ 4/15)
    (hcomm : |Matrix.trace (A * B * A⁻¹ * B⁻¹).val - 2| < 16/225) :
    (A 0 0 - A 1 1)^2 * (1 + |B 0 1 * B 1 0|) < 1 ∧
    max |A 0 0| |A 1 1| * |A 0 0 - A 1 1| +
      |B 0 1 * B 1 0| * (A 0 0 - A 1 1)^2 < 1 := by
  have hd := A.property
  rw [Matrix.det_fin_two, hb, hc] at hd
  have hprod : A 0 0 * A 1 1 = 1 := by simpa using hd
  have hsmall : (A 0 0 - A 1 1)^2 ≤ 4/15 := by
    rw [Matrix.trace_fin_two] at htrace
    nlinarith
  have hm := max_diagonal_factor_bound _ _ hprod hsmall
  rw [diagonal_trace_commutator A B hb hc, abs_mul, abs_neg, abs_pow, sq_abs] at hcomm
  constructor <;> nlinarith

theorem trace_square_bound_of_displacement (A : SL(2, ℝ))
    (hA : dist UpperHalfPlane.I (A • UpperHalfPlane.I) < 1/2) :
    (Matrix.trace A.val)^2 - 4 < 4/15 := by
  have hs := symmetricSize_lt_of_displacement A hA
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two]
  dsimp [symmetricSize] at hs
  nlinarith [sq_nonneg (A 0 1 - A 1 0)]

end WP.Geometry.HyperbolicMargulis
