import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreGradientPair
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEnergy

/-! An actual fibre energy from a curvature density and a finite collection of
holomorphic charts. All three linear maps are constructed by integration and differentiation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

open scoped RealInnerProductSpace

variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] {C : Cover ι}

namespace Tests

variable (T : Tests C V) {Ω : ι → ℂ → ℝ} (hΩ : ∀ i, Continuous (Ω i))

def eval : V →ₗ[ℝ] (ι × ℂ) → ℝ where
  toFun v z := T.value v z.1 z.2
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

def mean (hΩ : ∀ i, Continuous (Ω i)) : V →ₗ[ℝ] ℝ where
  toFun v := C.integral fun i z => T.value v i z * Ω i z
  map_add' v w := by
    unfold Cover.integral
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    erw [← integral_add (weight_int (C := C) i ((T.smooth v i).continuous.mul (hΩ i)))
      (weight_int (C := C) i ((T.smooth w i).continuous.mul (hΩ i)))]
    simp [add_mul, mul_add]
  map_smul' c v := by
    change _ = c * _
    unfold Cover.integral
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring

def energy (hΩ : ∀ i, Continuous (Ω i)) : Energy (ι × ℂ) V (Hilbert ι) where
  value := T.eval
  mean := T.mean hΩ
  gradient := T.gradient

def residual (Ω : ι → ℂ → ℝ) (t : V) (i : ι) (z : ℂ) :=
  Ω i z - hessian Radial.J (T.value t i) 1 Complex.I z

include hΩ in
theorem continuous_residual (t : V) (i : ι) :
    Continuous (T.residual Ω t i) := by
  have hJ (u : ℂ) : Radial.J (Radial.J u) = -u := by
    change Complex.I * (Complex.I * u) = -u
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  exact (hΩ i).sub ((hessian_closed hJ (T.smooth t i)).smooth _ _).continuous

theorem test (hn : ∀ i z, 0 ≤ C.weight i i z) (s t : V) :
    (T.energy hΩ).test t s =
      C.integral fun i z => T.value s i z * T.residual Ω t i z := by
  change C.integral (fun i z => T.value s i z * Ω i z) -
    (4 * π)⁻¹ * ⟪T.gradient t, T.gradient s⟫ = _
  rw [← T.parts hn s t]
  unfold Cover.integral
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hJ (u : ℂ) : Radial.J (Radial.J u) = -u := by
    change Complex.I * (Complex.I * u) = -u
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hf := ((hessian_closed hJ (T.smooth t i)).smooth 1 Complex.I).continuous
  erw [← integral_sub (weight_int (C := C) i ((T.smooth s i).continuous.mul (hΩ i)))
    (weight_int (C := C) i ((T.smooth s i).continuous.mul hf))]
  simp only [residual, mul_sub, Pi.mul_apply]

end Tests

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
