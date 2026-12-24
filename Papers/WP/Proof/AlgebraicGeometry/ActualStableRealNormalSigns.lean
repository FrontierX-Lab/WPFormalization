import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWing
import Papers.WP.Proof.Geometry.NoAsymptoticAxes

/-! Signs of a framed deck motion to a different translate of the initial cuff. -/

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

def aligned (A : SL(2, ℝ)) : Prop :=
  0 < A 0 0 ∧ A 0 1 < 0 ∧ 0 < A 1 0 ∧ A 1 1 < 0

private theorem coeff (A : SL(2, ℝ)) (hA : 1 < |frameSeparation A|)
    (hp : 0 < (A • axis 0).re) :
    0 < A 0 0 * A 1 0 ∧ 0 < A 0 1 * A 1 1 := by
  have h := div_pos hp (A • axis 0).im_pos
  rw [smul_axis_re_div_im, Real.exp_zero, mul_one, div_one] at h
  have h₁ : 0 < A 0 0 * A 1 0 * (A 0 1 * A 1 1) := by
    have h₂ : 1 < |frameSeparation A| ^ 2 := one_lt_pow₀ hA (by decide)
    rw [sq_abs, frameSeparation_sq] at h₂
    linarith
  rcases mul_pos_iff.mp h₁ with h'|h'
  · exact h'
  linarith [h'.1, h'.2]

theorem aligned_or_neg (A : SL(2, ℝ)) (hA : 1 < |frameSeparation A|)
    (hp : 0 < (A • axis 0).re) (hq : 0 < (A⁻¹ • axis 0).re) :
    aligned A ∨ aligned (-A) := by
  have he : frameSeparation A⁻¹ = frameSeparation A := by
    norm_num [frameSeparation, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ring
  obtain ⟨hac, hbd⟩ := coeff A hA hp
  obtain ⟨hdc, _⟩ := coeff A⁻¹ (he.symm ▸ hA) hq
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at hdc
  change 0 < A 1 1 * -A 1 0 at hdc
  simp only [aligned, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  rcases mul_pos_iff.mp hac with h|h
  · left
    have hd := neg_of_mul_pos_left hdc (neg_nonpos.mpr h.2.le)
    exact ⟨h.1, neg_of_mul_pos_left hbd hd.le, h.2, hd⟩
  right
  have hd := pos_of_mul_pos_left hdc (neg_nonneg.mpr h.2.le)
  exact ⟨neg_pos.mpr h.1, neg_neg_of_pos (pos_of_mul_pos_left hbd hd.le),
    neg_pos.mpr h.2, neg_neg_of_pos hd⟩

theorem aligned_signed (G : Subgroup SL(2, ℝ)) [DiscreteTopology G]
    (x : ℝ) (hx : x ≠ 0) (hxG : diagonal x ∈ G ∨ -diagonal x ∈ G)
    (A : SL(2, ℝ)) (ha : A ∈ G) (hh : Disjoint (range axis) (range (conjugateAxis A)))
    (hp : 0 < (A • axis 0).re) (hq : 0 < (A⁻¹ • axis 0).re) :
    aligned A ∨ aligned (-A) := by
  apply aligned_or_neg A _ hp hq
  refine frameSeparation_abs_gt_one G x x hx hx hxG A ?_ hh
  rcases hxG with h|h
  · exact Or.inl (G.mul_mem (G.mul_mem ha h) (G.inv_mem ha))
  right
  simpa only [mul_neg, neg_mul] using G.mul_mem (G.mul_mem ha h) (G.inv_mem ha)

end WP.Geometry.HyperbolicGaps.Normal
