import Papers.WP.Proof.Geometry.HorizontalCyclicAction

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification

/-- Exact displacement of an actual horizontal parabolic isometry. -/
theorem horizontal_displacement (q : ℝ) (z : ℍ) :
    dist z (q +ᵥ z) = 2 * Real.arsinh (|q| / (2 * z.im)) := by
  rw [UpperHalfPlane.dist_eq]
  congr 2
  simp only [UpperHalfPlane.vadd_im, Real.sqrt_mul_self z.im_pos.le]
  congr 1
  rw [dist_comm]
  simp [UpperHalfPlane.coe_vadd, dist_eq_norm]

/-- The actual Euclidean horoball selected by a horizontal shift and a
positive hyperbolic displacement threshold. -/
def horoball (q e : ℝ) : Set ℍ :=
  {z | |q| / (2 * Real.sinh e) < z.im}

theorem isOpen_horoball (q e : ℝ) : IsOpen (horoball q e) :=
  isOpen_lt continuous_const UpperHalfPlane.continuous_im

theorem mem_horoball_iff (q e : ℝ) (he : 0 < e) (z : ℍ) :
    z ∈ horoball q e ↔ dist z (q +ᵥ z) < 2 * e := by
  rw [horizontal_displacement]
  have hs : 0 < Real.sinh e := Real.sinh_pos_iff.mpr he
  change |q| / (2 * Real.sinh e) < z.im ↔ _
  rw [div_lt_iff₀ (mul_pos (by norm_num) hs), mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]
  conv_rhs => rw [← Real.sinh_lt_sinh, Real.sinh_arsinh,
    div_lt_iff₀ (mul_pos (by norm_num) z.im_pos)]
  ring_nf

theorem signed_mem_horoball_iff (A : SL(2, ℝ)) (q e : ℝ)
    (hA : A = unipotent q ∨ A = -unipotent q) (he : 0 < e) (z : ℍ) :
    z ∈ horoball q e ↔ dist z (A • z) < 2 * e := by
  rw [signed_unipotent_action A q hA]
  exact mem_horoball_iff q e he z

@[simp] theorem horizontal_mem_horoball (q e t : ℝ) (z : ℍ) :
    t +ᵥ z ∈ horoball q e ↔ z ∈ horoball q e := by
  simp [horoball]

end WP.Geometry.HyperbolicCusps
