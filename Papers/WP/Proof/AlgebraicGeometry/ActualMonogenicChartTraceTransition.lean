import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicChartDualModule
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicDerivativeTrace

/-! Changing actual monic coordinates changes their genuine dual frames
by the exact quotient of their derivatives where those are invertible. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace WP.AlgebraicGeometry

variable {R B : Type} [CommRing R] [Nontrivial R] [CommRing B] [Algebra R B]

/-- The original derivative of the defining monic equation, read in
the original source algebra. -/
def actualMonogenicChartDerivative {p : R[X]} (e : AdjoinRoot p ≃ₐ[R] B) : B :=
  e (aeval (AdjoinRoot.root p) p.derivative)

/-- The genuine trace on the original source is the normalized native
monic frame evaluated against the derivative of its original equation. -/
theorem actualMonogenicChart_trace_eq_frame_derivative
    {p : R[X]} (hp : p.Monic) (e : AdjoinRoot p ≃ₐ[R] B) (a : B) :
    letI := actualFiniteAlgebraDualModule (R := R) (B := B)
    Algebra.trace R B a =
      actualMonogenicChartDualFrame hp e 1 (actualMonogenicChartDerivative e * a) := by
  rw [actualMonogenicChartDualFrame_apply, map_one, one_mul, actualMonogenicChartDerivative]
  have hMul : e.symm (e (aeval (AdjoinRoot.root p) p.derivative) * a) =
      aeval (AdjoinRoot.root p) p.derivative * e.symm a := by
    exact (map_mul e.symm _ _).trans
      (congrArg (· * e.symm a) (e.symm_apply_apply _))
  rw [hMul, ← actualMonogenic_trace_eq_coefficient_derivative hp]
  exact (Algebra.trace_eq_of_algEquiv e.symm a).symm

/-- Two original monic chart frames agree by the derivative ratio at
any actual scalar ring where the second derivative is a unit. -/
theorem actualMonogenicChart_dualFrame_derivativeTransition
    {p q : R[X]} (hp : p.Monic) (hq : q.Monic)
    (e : AdjoinRoot p ≃ₐ[R] B) (g : AdjoinRoot q ≃ₐ[R] B)
    (v : Bˣ) (hv : (v : B) = actualMonogenicChartDerivative g) (a : B) :
    letI := actualFiniteAlgebraDualModule (R := R) (B := B)
    actualMonogenicChartDualFrame hq g 1 a =
      actualMonogenicChartDualFrame hp e 1
        ((actualMonogenicChartDerivative e * ↑v⁻¹) * a) := by
  have h := actualMonogenicChart_trace_eq_frame_derivative hq g (↑v⁻¹ * a)
  rw [← hv, ← mul_assoc, Units.mul_inv, one_mul] at h
  rw [← h, actualMonogenicChart_trace_eq_frame_derivative hp e, mul_assoc]

end WP.AlgebraicGeometry
