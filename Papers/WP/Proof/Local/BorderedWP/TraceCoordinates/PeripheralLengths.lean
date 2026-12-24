import Papers.WP.Proof.Local.BorderedWP.Representations
import Papers.WP.Proof.Geometry.HyperbolicClassification

/-! The absolute trace and the positive lift of each actual marked peripheral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial

theorem sl_mk_eq_sign (A B : SL(2,ℝ))
    (h : (QuotientGroup.mk A : PSL2) = QuotientGroup.mk B) : A = B ∨ A = -B := by
  have hc : A⁻¹ * B ∈ Subgroup.center SL(2,ℝ) := QuotientGroup.eq.mp h
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hrs : r = 1 ∨ r = -1 := sq_eq_one_iff.mp (by simpa using hr)
  have hC : A⁻¹ * B = 1 ∨ A⁻¹ * B = -1 := by
    rcases hrs with hr | hr
    · left
      apply Subtype.ext
      rw [← hscalar, hr]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.scalar]
    · right
      apply Subtype.ext
      rw [← hscalar, hr]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.scalar]
  rcases hC with he | he
  · exact Or.inl (inv_mul_eq_one.mp he)
  · right
    have hB : B = -A := by
      calc
        B = A * (A⁻¹ * B) := by group
        _ = A * (-1) := congrArg (fun a : SL(2,ℝ) => A * a) he
        _ = -A := by simp
    rw [hB, neg_neg]

theorem projective_class_neg_eq (A : SL(2,ℝ)) :
    (QuotientGroup.mk (-A) : PSL2) = QuotientGroup.mk A := by
  let q := QuotientGroup.mk' (Subgroup.center (SL(2,ℝ)))
  have hC : (-1 : SL(2,ℝ)) ∈ Subgroup.center (SL(2,ℝ)) := by
    apply Subgroup.mem_center_iff.mpr
    intro B
    simp only [neg_mul, mul_neg, one_mul, mul_one]
  have hQ : q (-1 : SL(2,ℝ)) = 1 := (QuotientGroup.eq_one_iff _).mpr hC
  change q (-A) = q A
  rw [← neg_one_mul, map_mul, hQ, one_mul]

theorem abs_trace_eq_of_projective_eq (A B : SL(2,ℝ))
    (h : (QuotientGroup.mk A : PSL2) = QuotientGroup.mk B) :
    |Matrix.trace A.val| = |Matrix.trace B.val| := by
  rcases sl_mk_eq_sign A B h with rfl | h
  · rfl
  · rw [h, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg]

theorem parabolic_abs_trace (A : SL(2,ℝ))
    (hA : IsParabolicPSL (QuotientGroup.mk A)) : |Matrix.trace A.val| = 2 := by
  obtain ⟨B, hB, hPar⟩ := hA
  rw [abs_trace_eq_of_projective_eq A B hB.symm]
  have hd := hPar.2
  rw [Matrix.discr_fin_two, B.property] at hd
  rcases le_total 0 (Matrix.trace B.val) with ht | ht
  · rw [abs_of_nonneg ht]
    nlinarith
  · rw [abs_of_nonpos ht]
    nlinarith

private theorem labelled_peripheral_abs_trace {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (rho : MarkedRepresentation P L)
    (i : Fin n) (A : SL(2,ℝ))
    (hA : (QuotientGroup.mk A : PSL2) = rho.val.hom (P.generator i)) :
    |Matrix.trace A.val| = 2 * Real.cosh (L i / 2) := by
  by_cases hz : L i = 0
  · have hp : IsParabolicPSL (rho.val.hom (P.generator i)) := by
      apply (rho.property.cusps (P.generator i)).mpr
      exact ⟨i, 1, 1, hz, by norm_num, by simp⟩
    rw [hz, zero_div, Real.cosh_zero, mul_one]
    exact parabolic_abs_trace A (hA.symm ▸ hp)
  · have hPos := lt_of_le_of_ne (rho.property.nonnegative i) (Ne.symm hz)
    have hAx : IsAxial (QuotientGroup.mk A : PSL2) := hA.symm ▸ rho.property.boundary_axial i hPos
    have hm := Classification.abs_trace_eq_cosh_translationLength A ((isAxial_mk_iff A).mp hAx)
    change |Matrix.trace A.val| = 2 * Real.cosh (physicalLength (QuotientGroup.mk A) / 2) at hm
    rwa [hA, rho.property.boundary_length i hPos] at hm

/-- Any genuine lift of an unsigned labelled conjugate has the exact marked length trace. -/
theorem peripheral_abs_trace {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (rho : MarkedRepresentation P L)
    (i : Fin n) (b : Deck R.val)
    (hb : ∃ d : Deck R.val,
      b = d * P.generator i * d⁻¹ ∨ b = d * (P.generator i)⁻¹ * d⁻¹)
    (A : SL(2,ℝ)) (hA : (QuotientGroup.mk A : PSL2) = rho.val.hom b) :
    |Matrix.trace A.val| = 2 * Real.cosh (L i / 2) := by
  obtain ⟨d, hd⟩ := hb
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (rho.val.hom (P.generator i))
  obtain ⟨D, hD⟩ := QuotientGroup.mk_surjective (rho.val.hom d)
  rcases hd with he | he
  · rw [abs_trace_eq_of_projective_eq A (D * B * D⁻¹) (by
      rw [hA, he, map_mul, map_mul, map_inv, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, hD, hB])]
    rw [trace_conjugate]
    exact labelled_peripheral_abs_trace rho i B hB
  · rw [abs_trace_eq_of_projective_eq A (D * B⁻¹ * D⁻¹) (by
      rw [hA, he, map_mul, map_mul, map_inv, map_inv, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, hD, hB])]
    rw [trace_conjugate, Uniqueness.trace_inv]
    exact labelled_peripheral_abs_trace rho i B hB

/-- The positive-trace lift exists for every genuine labelled peripheral. -/
theorem exists_positive_peripheral_lift {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ} (rho : MarkedRepresentation P L)
    (i : Fin n) (b : Deck R.val)
    (hb : ∃ d : Deck R.val,
      b = d * P.generator i * d⁻¹ ∨ b = d * (P.generator i)⁻¹ * d⁻¹) :
    ∃ A : SL(2,ℝ), (QuotientGroup.mk A : PSL2) = rho.val.hom b ∧
      Matrix.trace A.val = 2 * Real.cosh (L i / 2) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (rho.val.hom b)
  have ht := peripheral_abs_trace rho i b hb A hA
  rcases le_total 0 (Matrix.trace A.val) with h | h
  · exact ⟨A, hA, (abs_of_nonneg h).symm.trans ht⟩
  · refine ⟨-A, (projective_class_neg_eq A).trans hA, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
    exact (abs_of_nonpos h).symm.trans ht

#print axioms peripheral_abs_trace
#print axioms exists_positive_peripheral_lift

end WP.V5.Local.BorderedWP.TraceCoordinates
