import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreGradientSpace

/-! The normalized L² inner product in disk coordinates is the actual gradient integral. -/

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

variable (T : Tests C V) (hn : ∀ i z, 0 ≤ C.weight i i z)

include hn in
theorem component_pair (i : ι) (a : ℂ) (v w : V) :
    ⟪T.component i a v, T.component i a w⟫ =
      ∫ z, C.weight i i z * (dir a (T.value v i) z * dir a (T.value w i) z) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(T.finite i a v).coeFn_toLp, (T.finite i a w).coeFn_toLp] with z hv hw
  change ⟪(T.finite i a v).toLp _ z, (T.finite i a w).toLp _ z⟫ = _
  rw [Real.inner_apply, hv, hw, weighted, weighted, mul_mul_mul_comm,
    ← sq, Real.sq_sqrt (hn i z)]

theorem weight_int (i : ι) {f : ℂ → ℝ} (h : Continuous f) :
    Integrable (fun z => C.weight i i z * f z) :=
  ((C.smooth i i).continuous.mul h).integrable_of_hasCompactSupport
    ((C.compact i).mul_right (f' := f))

include hn in
theorem gradient_pair (v w : V) :
    ⟪T.gradient v, T.gradient w⟫ = C.pairing (T.field v) (T.field w) := by
  rw [PiLp.inner_apply, Cover.pairing, Cover.integral]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change ⟪T.component i 1 v, T.component i 1 w⟫ +
    ⟪T.component i Complex.I v, T.component i Complex.I w⟫ =
      ∫ z, C.weight i i z * dot (T.value v i) (T.value w i) z
  have hi (a : ℂ) := weight_int (C := C) i
    (((smooth_dir (T.smooth v i) a).mul (smooth_dir (T.smooth w i) a)).continuous)
  rw [T.component_pair hn, T.component_pair hn, ← integral_add (hi _) (hi _)]
  simp [dot, mul_add]

include hn in
theorem parts (v w : V) :
    C.integral (fun i z => T.value v i z * hessian Radial.J (T.value w i) 1 Complex.I z) =
      (4 * π)⁻¹ * ⟪T.gradient w, T.gradient v⟫ := by
  rw [T.gradient_pair hn, C.pairing_swap]
  exact C.green (T.field v) (T.field w)

end Tests

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
