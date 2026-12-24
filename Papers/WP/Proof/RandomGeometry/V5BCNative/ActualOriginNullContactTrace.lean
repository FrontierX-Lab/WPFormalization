import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCofiniteNullSupport

/-! A null first-contact tie is the exact signed trace tie of the original peripheral products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

private theorem trace_unipotent_product_in_relative_frame (N : SL(2, ℝ)) :
    Matrix.trace (unipotent 1 * (N * unipotent 1 * N⁻¹)).val = 2 - (N 1 0)^2 := by
  have hD := N.det_coe
  rw [Matrix.det_fin_two] at hD
  norm_num [Matrix.trace_fin_two,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Matrix.vecMul,Matrix.mulVec,
    dotProduct,Fin.sum_univ_two,unipotent]
  linear_combination 2 * hD

/-- After the unique trace-two sign choices, the actual origin and retained peripheral
product has signed trace two minus the relative lower-left square. -/
theorem actual_origin_retained_peripheral_contact_trace (P Q p f : SL(2, ℝ))
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) :
    ∃ p' f' : SL(2, ℝ), (p' = p ∨ p' = -p) ∧ (f' = f ∨ f' = -f) ∧
      inFrame P p' = unipotent 1 ∧ inFrame Q f' = unipotent 1 ∧
      ∀ a : SL(2, ℝ), Matrix.trace (p' * (a⁻¹ * f' * a)).val =
        2 - ((P⁻¹ * a⁻¹ * Q) 1 0)^2 := by
  have hSigned (A T : SL(2, ℝ))
      (h : inFrame A T = unipotent 1 ∨ inFrame A T = -unipotent 1) :
      ∃ T' : SL(2, ℝ), (T' = T ∨ T' = -T) ∧ inFrame A T' = unipotent 1 := by
    rcases h with h | h
    · exact ⟨T,Or.inl rfl,h⟩
    · refine ⟨-T,Or.inr rfl,?_⟩
      have hNeg : inFrame A (-T) = -(inFrame A T) := by
        simp [inFrame,mul_neg,neg_mul]
      rw [hNeg,h,neg_neg]
  obtain ⟨p',hp',hP'⟩ := hSigned P p hP
  obtain ⟨f',hf',hQ'⟩ := hSigned Q f hQ
  refine ⟨p',f',hp',hf',hP',hQ',?_⟩
  intro a
  let N := P⁻¹ * a⁻¹ * Q
  have hProd : inFrame P (p' * (a⁻¹ * f' * a)) =
      inFrame P p' * (N * inFrame Q f' * N⁻¹) := by
    dsimp only [inFrame,N]
    group
  rw [←trace_inFrame P (p' * (a⁻¹ * f' * a)),hProd,hP',hQ']
  exact trace_unipotent_product_in_relative_frame N

end WP.V5.Brownian.BC
