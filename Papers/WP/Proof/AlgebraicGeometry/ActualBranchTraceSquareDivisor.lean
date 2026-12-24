import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceDivision
/-! Divisibility of trace functionals on a normal affine curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Free R B]

variable [IsDomain R] [Algebra ℚ R] {d : R}

omit [IsDomain R] in
theorem trace_mem (x : B) (h : ∀ b, d ∣ Algebra.trace R B (x * b))
    (P : Ideal B) [P.IsMaximal] (hP : algebraMap R B d ∈ P) : x ∈ P := by
  let _ := Ideal.Quotient.field P
  let e := Ideal.Quotient.mkₐ R P
  let _ : CharZero (B ⧸ P) :=
    charZero_of_injective_ringHom ((algebraMap R (B ⧸ P)).comp (algebraMap ℚ R)).injective
  have he : algebraMap R (B ⧸ P) d = 0 := by
    rw [← e.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hP
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply eval_zero e
  intro b
  obtain ⟨c,hc⟩ := h b
  rw [hc, map_mul, he, zero_mul]

theorem square_divisor [IsDedekindDomain B] (hd : d ≠ 0) (x : B)
    (h : ∀ b, d ^ 2 ∣ Algebra.trace R B (x * b)) : algebraMap R B d ∣ x := by
  have hd' : algebraMap R B d ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective R B).ne hd
  apply division _ _ hd'
  intro P hP hp s y he
  apply trace_mem (d := d) s _ P hp
  intro b
  obtain ⟨z,hz⟩ := h (y * b)
  have h₁ : x * (y * b) = d • (s * b) := by
    rw [← mul_assoc, ← he, mul_assoc,Algebra.smul_def]
  rw [h₁,map_smul,smul_eq_mul,sq,mul_assoc] at hz
  exact ⟨z,mul_left_cancel₀ hd hz⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
