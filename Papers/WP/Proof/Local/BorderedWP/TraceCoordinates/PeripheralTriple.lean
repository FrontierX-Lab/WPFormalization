import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths

/-! Trace assembly from an actual peripheral presentation and its sign. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial

/-- Two noncommuting trace-two parabolics with parabolic product have negative product trace. -/
theorem trace_mul_neg_of_trace_two_pair (A B : SL(2,ℝ))
    (hA : Matrix.trace A.val = 2) (hB : Matrix.trace B.val = 2)
    (hprod : |Matrix.trace (A * B).val| = 2) (hNon : ¬ Commute A B) :
    Matrix.trace (A * B).val = -2 := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hprod with hp | hp
  · exfalso
    obtain ⟨Q, s, hQ⟩ := AxisClassification.normal_form_trace_two A hA
    let C := Q⁻¹ * B * Q
    let U := AxisClassification.unipotent s
    have hA' : A = Q * U * Q⁻¹ := hQ
    have hB' : B = Q * C * Q⁻¹ := by
      dsimp only [C]
      group
    have hC : Matrix.trace C.val = 2 := by
      have he : C = Q⁻¹ * B * (Q⁻¹)⁻¹ := by simp [C]
      rw [he, trace_conjugate, hB]
    have hUC : Matrix.trace (U * C).val = 2 := by
      have he : A * B = Q * (U * C) * Q⁻¹ := by rw [hA', hB']; group
      rwa [he, trace_conjugate] at hp
    have hEntry : Matrix.trace (U * C).val = Matrix.trace C.val + s * C 1 0 := by
      change Matrix.trace (U.val * C.val) = _
      simp [U, AxisClassification.unipotent, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    have hOff : s * C 1 0 = 0 := by linarith
    apply hNon
    change A * B = B * A
    rw [hA', hB']
    have hComm : U * C = C * U := by
      rcases mul_eq_zero.mp hOff with hs | hc
      · have h1 : U = 1 := by
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [U, AxisClassification.unipotent, hs]
        simp [h1]
      · have hd := C.property
        rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
        have ht : C 0 0 + C 1 1 = 2 := by simpa [Matrix.trace_fin_two] using hC
        have h₀ : C 0 0 = 1 := by
          nlinarith only [hd, ht, sq_nonneg (C 0 0 - 1),
            congrArg (fun x : ℝ => x * C 0 0) ht]
        have h₁ : C 1 1 = 1 := by linarith
        apply Subtype.ext
        change U.val * C.val = C.val * U.val
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [U, AxisClassification.unipotent, Matrix.mul_apply, Fin.sum_univ_two, hc, h₀, h₁, add_comm]
    calc
      _ = Q * (U * C) * Q⁻¹ := by group
      _ = Q * (C * U) * Q⁻¹ := by rw [hComm]
      _ = _ := by group
  · exact hp

/-- The signed product determines the last lift directly on the original represented group. -/
theorem exists_peripheral_lift_triple {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3}
    {L : Fin 3 → ℝ} (rho : MarkedRepresentation P L)
    (b : Fin 3 → Deck R.val) (hprod : b 0 * b 1 * b 2 = 1)
    (hlabel : ∀ j : Fin 3, ∃ d : Deck R.val,
      b j = d * P.generator j * d⁻¹ ∨ b j = d * (P.generator j)⁻¹ * d⁻¹)
    (A B : SL(2,ℝ)) (hA : (QuotientGroup.mk A : PSL2) = rho.val.hom (b 0))
    (hB : (QuotientGroup.mk B : PSL2) = rho.val.hom (b 1))
    (hAt : Matrix.trace A.val = 2 * Real.cosh (L 0 / 2))
    (hBt : Matrix.trace B.val = 2 * Real.cosh (L 1 / 2))
    (ht : Matrix.trace (A * B).val < 0) :
    ∃ lift : Fin 3 → SL(2,ℝ),
      (∀ j : Fin 3, (QuotientGroup.mk (lift j) : PSL2) = rho.val.hom (b j)) ∧
      lift 0 * lift 1 * lift 2 = 1 ∧
      Matrix.trace (lift 0).val = 2 * Real.cosh (L 0 / 2) ∧
      Matrix.trace (lift 1).val = 2 * Real.cosh (L 1 / 2) ∧
      Matrix.trace (lift 2).val = -(2 * Real.cosh (L 2 / 2)) := by
  let C := (A * B)⁻¹
  have hb : (b 0 * b 1)⁻¹ = b 2 := by
    calc
      (b 0 * b 1)⁻¹ = (b 0 * b 1)⁻¹ * (b 0 * b 1 * b 2) := by rw [hprod, mul_one]
      _ = b 2 := by group
  have hC : (QuotientGroup.mk C : PSL2) = rho.val.hom (b 2) := by
    change (QuotientGroup.mk (A * B)⁻¹ : PSL2) = rho.val.hom (b 2)
    rw [QuotientGroup.mk_inv, QuotientGroup.mk_mul, hA, hB, ← map_mul, ← map_inv, hb]
  have hCt : Matrix.trace C.val = -(2 * Real.cosh (L 2 / 2)) := by
    have h := peripheral_abs_trace rho 2 (b 2) (hlabel 2) C hC
    change |Matrix.trace ((A * B)⁻¹).val| = _ at h
    rw [Uniqueness.trace_inv, abs_of_neg ht] at h
    change Matrix.trace ((A * B)⁻¹).val = _
    rw [Uniqueness.trace_inv]
    linarith
  let lift : Fin 3 → SL(2,ℝ) := ![A,B,C]
  refine ⟨lift, ?_, ?_, hAt, hBt, hCt⟩
  · intro j
    fin_cases j
    · exact hA
    · exact hB
    · exact hC
  · change A * B * (A * B)⁻¹ = 1
    group

#print axioms trace_mul_neg_of_trace_two_pair
#print axioms exists_peripheral_lift_triple

end WP.V5.Local.BorderedWP.TraceCoordinates
