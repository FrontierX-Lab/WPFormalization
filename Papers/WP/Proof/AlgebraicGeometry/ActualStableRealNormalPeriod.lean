import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalConvexShadow
import Papers.WP.Proof.Geometry.ActualConvexBoundaryStabilizers

/-! The full deck stabilizer of a boundary wall acts by its integral arclength shifts. -/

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

def same (A B : SL(2, ℝ)) := A = B ∨ A = -B

theorem same.symm {A B : SL(2, ℝ)} (h : same A B) : same B A := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr (neg_neg _).symm

theorem same.trans {A B D : SL(2, ℝ)} (h : same A B) (k : same B D) : same A D := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [same]

theorem same.mul {A B D E : SL(2, ℝ)} (h : same A B) (k : same D E) :
    same (A * D) (B * E) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [same]

theorem same.returns {A B : SL(2, ℝ)} (h : same A B) (s : ℝ) :
    returns A s ↔ returns B s := by
  rcases h with rfl|rfl
  · rfl
  exact returns_neg _ _

theorem same.applied {A B : SL(2, ℝ)} (h : same A B) (z : ℍ) : A • z = B • z := by
  rcases h with rfl|rfl
  · rfl
  exact WP.Geometry.HyperbolicModel.Axial.neg_smul _ _

theorem axis_matrix (A : SL(2, ℝ)) (r : ℝ) (he : ∀ t, A • axis t = axis (t + r)) :
    same A (diagonal r) := by
  have e (t : ℝ) : A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2 = (Real.exp r)⁻¹ := by
    have h := congrArg UpperHalfPlane.im (he t)
    rw [smul_axis_im, axis_im, Real.exp_add] at h
    rw [div_eq_mul_inv] at h
    exact inv_eq_iff_eq_inv.mp (mul_left_cancel₀ (Real.exp_ne_zero _) h)
  have e₀ := e 0
  have e₁ := e (Real.log 2)
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at e₁
  rw [Real.exp_zero] at e₀
  have hc : A 1 0 = 0 := by nlinarith
  have hd := A.property
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  have hn : A 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
  have hb : A 0 1 = 0 := by
    have h := smul_axis_re_div_im A 0
    rw [he, axis_re, zero_div, hc, mul_zero, zero_mul, zero_add, Real.exp_zero, div_one] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hn
  have h' : A 1 1 ^ 2 = (Real.exp (r / 2))⁻¹ ^ 2 := by
    rw [inv_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    simpa only [hc, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] using e₀
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with hd'|hd'
  · left
    have ha : A 0 0 = Real.exp (r / 2) := by
      rw [hd', ← div_eq_mul_inv, div_eq_iff (Real.exp_ne_zero _), one_mul] at hd
      exact hd
    apply Subtype.ext
    rw [diagonal_val]
    ext k l
    fin_cases k <;> fin_cases l <;> simp [ha, hb, hc, hd']
  right
  have ha : A 0 0 = -Real.exp (r / 2) := by
    rw [hd', mul_neg, ← div_eq_mul_inv, neg_eq_iff_eq_neg, div_eq_iff (Real.exp_ne_zero _),
      neg_one_mul] at hd
    exact hd
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_neg, diagonal_val]
  ext k l
  fin_cases k <;> fin_cases l <;> simp [ha, hb, hc, hd']

end WP.Geometry.HyperbolicGaps.Normal
