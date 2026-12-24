import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendInterior

/-! A trace bound for the separation of distinct translates of a cuff. -/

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


namespace Short

def size (A : SL(2, ℝ)) : ℝ := -A 0 1 * A 1 0

theorem size_same {A B : SL(2, ℝ)} (h : same A B) : size A = size B := by
  rcases h with h|h
  · rw [h]
  rw [h,size,size,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,Matrix.neg_apply]
  ring

theorem size_slide (A : SL(2, ℝ)) (s : ℝ) : size (slide A s) = size A := by
  obtain ⟨_,h,k,_⟩ := slide_entries A s
  rw [size,size,h,k]
  field_simp

theorem size_inverse (A : SL(2, ℝ)) : size A⁻¹ = size A := by
  norm_num [size,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]

theorem size_identity (A : SL(2, ℝ)) (x : ℝ) :
    let D := Real.exp (x / 2)
    let u := tau A
    let v := -tau (slide A (-x))
    (size A - 1) * ((D - 1) ^ 2 * (D + 1) ^ 2) =
      D * ((u + D * v) * (v + D * u)) := by
  intro D u v
  have h : size A - 1 = -A 0 0 * A 1 1 := by
    have h' := A.property
    rw [Matrix.det_fin_two] at h'
    unfold size
    linarith
  have hv : v = -(A 0 0 / D + A 1 1 * D) := by
    obtain ⟨e,_,_,f⟩ := slide_entries A (-x)
    unfold v tau
    rw [e,f,neg_div,Real.exp_neg,div_inv_eq_mul,← div_eq_mul_inv]
  rw [h,hv]
  unfold u tau
  have hd : 0 < D := Real.exp_pos _
  field_simp
  ring

def lower (x : ℝ) : ℝ := 1 + 4 * Real.exp (x / 2) / (Real.exp (x / 2) - 1) ^ 2

theorem lower_pos (x : ℝ) : 0 < lower x := by unfold lower; positivity

theorem lower_le {A : SL(2, ℝ)} {x : ℝ} (ha : neighbors A x) : lower x ≤ size A := by
  let D := Real.exp (x / 2)
  have h : 1 < D := Real.one_lt_exp_iff.mpr (half_pos ha.length)
  have hD : 0 < D := Real.exp_pos _
  have hp : 0 < D - 1 := sub_pos.mpr h
  change 1 + 4 * D / (D - 1) ^ 2 ≤ _
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (D + 1) ^ 2 by positivity)
  rw [mul_assoc (size A - 1),size_identity]
  let u := tau A
  let v := -tau (slide A (-x))
  have hu : 2 ≤ u := ha.left
  have hv : 2 ≤ v := by unfold v; linarith [ha.right]
  have h₁ := mul_le_mul_of_nonneg_left hu hD.le
  have h₂ := mul_le_mul_of_nonneg_left hv hD.le
  calc
    _ = D * ((2 + D * 2) * (2 + D * 2)) := by ring
    _ ≤ D * ((u + D * v) * (v + D * u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (add_le_add hu h₂) (add_le_add hv h₁) (by positivity)
          (by linarith)) hD.le

end Short

end WP.Geometry.HyperbolicGaps.Normal
