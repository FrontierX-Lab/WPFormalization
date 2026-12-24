import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeAxialPeriod
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

/-! Distinct original cusp labels stay separated in every actual deck
translate of their normalized ideal frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open Matrix
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CuspFourier
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- The signed lower-left entry measures the literal finite pole of a
positive unit parabolic in determinant-one coordinates. -/
theorem actual_finite_wp_positive_cusp_lower_entry (Q : SL(2, ℝ)) :
    (Q * unipotent 1 * Q⁻¹) 1 0 = -(Q 1 0)^2 := by
  simp [unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- The original cusp label cannot be represented by a ray of a
different original cusp in any lift of the same deck atlas. -/
theorem actual_finite_wp_distinct_cusp_normalized_entry {Γ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Γ n) (i j : Fin n) (hne : i ≠ j) (g : S.lift.group) :
    let A := S.atlas.scaling (S.labels i)
    let B := S.atlas.scaling (S.labels j)
    (A⁻¹ * (g : SL(2, ℝ))⁻¹ * B) 1 0 ≠ 0 := by
  intro A B hZero
  let _ : DiscreteTopology S.lift.group := S.discrete
  let _ : IsCancelSMul S.lift.group ℍ := S.free
  let u := S.atlas.generator (S.labels j)
  let v := S.atlas.generator (S.labels i)
  let W := A⁻¹ * (g : SL(2, ℝ))⁻¹ * B
  let w : S.lift.group := g⁻¹ * u * g
  have hConj : A⁻¹ * (w : SL(2, ℝ)) * A =
      W * (B⁻¹ * (u : SL(2, ℝ)) * B) * W⁻¹ := by
    simp only [w,Subgroup.coe_mul,Subgroup.coe_inv,W]
    group
  have hLower : (A⁻¹ * (w : SL(2, ℝ)) * A) 1 0 = 0 := by
    rw [hConj]
    rcases atlas_generator_signed_frame S.lift.group S.atlas (S.labels j) with h | h
    · change B⁻¹ * (u : SL(2, ℝ)) * B = unipotent 1 at h
      rw [h,actual_finite_wp_positive_cusp_lower_entry,hZero]
      norm_num
    · change B⁻¹ * (u : SL(2, ℝ)) * B = -(unipotent 1) at h
      rw [h,mul_neg,neg_mul]
      change -((W * unipotent 1 * W⁻¹) 1 0) = 0
      rw [actual_finite_wp_positive_cusp_lower_entry,hZero]
      norm_num
  obtain ⟨m,hm⟩ := (S.atlas.stabilizer (S.labels i) w).mp hLower
  let E := S.lift.equivalence
  have hI : E v = S.peripheral.generator i := (Subtype.ext (S.generator_eq i)).symm
  have hJ : E u = S.peripheral.generator j := (Subtype.ext (S.generator_eq j)).symm
  have hPow : S.peripheral.generator j =
      (E g * S.peripheral.generator i * (E g)⁻¹)^m := by
    have hg : u = g * v^m * g⁻¹ := by
      change g⁻¹ * u * g = v^m at hm
      rw [←hm]
      group
    have h := congrArg E hg
    rw [map_mul,map_mul,map_inv,map_zpow,hI,hJ] at h
    rw [h,conj_zpow]
  obtain ⟨hj,hn⟩ := S.peripheral.primitive j
  rcases primitive_zpow_exponent _ _ hj hn m hPow with rfl | rfl
  · exact S.peripheral.distinct i j hne ⟨E g,Or.inl (by simpa only [zpow_one] using hPow)⟩
  · apply S.peripheral.distinct i j hne
    refine ⟨E g,Or.inr ?_⟩
    rw [hPow,_root_.zpow_neg_one]
    group

end WP.V5.Brownian.BC
