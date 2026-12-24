import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceAverage

/-! The trace of an endomorphism averaged over a formally unramified algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    (φ : B →ₗ[A] B)
variable (R) [Module.Finite R B] [Free R B]

theorem averaged_trace [Algebra.EssFiniteType A B] [Algebra.FormallyUnramified A B] :
    ∃ x : B, ∀ y, Algebra.trace R B (x * y) =
      LinearMap.trace R B ((φ.restrictScalars R).comp (LinearMap.mulLeft R y)) := by
  obtain ⟨e,he,hm⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct
    (R := A) (S := B) |>.mp inferInstance
  have ha (b : B) :
      average φ (((1 : B) ⊗ₜ[A] b) * e) = b * average φ e := by
    have h := he b
    rw [sub_mul, sub_eq_zero] at h
    rw [h, average_left]
  refine ⟨average φ e, fun y => ?_⟩
  let z := ((1 : B) ⊗ₜ[A] y) * e
  have h₁ : Algebra.TensorProduct.lmul' A z = y := by
    unfold z
    rw [map_mul, hm, Algebra.TensorProduct.lmul'_apply_tmul, one_mul, mul_one]
  have h₂ : (acting φ z).restrictScalars R = Algebra.lmul R B (average φ e * y) := by
    ext b
    change average φ (z * ((1 : B) ⊗ₜ[A] b)) = average φ e * y * b
    unfold z
    rw [mul_right_comm,Algebra.TensorProduct.tmul_mul_tmul,one_mul,ha,mul_comm (y * b),
      mul_assoc]
  have h := trace_acting R φ z
  rw [h₁,h₂] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
