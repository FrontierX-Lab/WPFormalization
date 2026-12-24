import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneGreen

/-! Green's formula for a finite disk presentation. Chart changes are holomorphic,
so no metric factor enters the Dirichlet integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

variable {ι : Type} [Fintype ι]

theorem dot_mul {f g t : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    dot (f * g) t z = f z * dot g t z + g z * dot f t z := by
  unfold dot
  rw [dir_mul hf hg, dir_mul hf hg]
  ring

namespace Cover

variable (C : Cover ι) (f g : Field C)

def integral (d : ι → ℂ → ℝ) :=
  ∑ i, ∫ z, C.weight i i z * d i z

def pairing := C.integral (fun i => dot (f.val i) (g.val i))

theorem local_green (i : ι) :
    (∫ z, C.weight i i z * (f.val i z * hessian Radial.J (g.val i) 1 Complex.I z)) =
      (4 * π)⁻¹ * ((∫ z, C.weight i i z * dot (f.val i) (g.val i) z) +
        ∫ z, f.val i z * dot (C.weight i i) (g.val i) z) := by
  have ht : Test (C.weight i i * f.val i) :=
    ⟨(C.smooth i i).mul (f.smooth i), (C.compact i).mul_right⟩
  have hs : Integrable (fun z => C.weight i i z * dot (f.val i) (g.val i) z) :=
    Continuous.integrable_of_hasCompactSupport
      ((C.smooth i i).mul (smooth_dot (f.smooth i) (g.smooth i))).continuous
        ((C.compact i).mul_right (f' := dot (f.val i) (g.val i)))
  have he : Integrable (fun z => f.val i z * dot (C.weight i i) (g.val i) z) :=
    Continuous.integrable_of_hasCompactSupport
      ((f.smooth i).mul (smooth_dot (C.smooth i i) (g.smooth i))).continuous
        ((compact_dot (C.compact i) (g.val i)).mul_left (f := f.val i))
  have hh := dot_green ht (g.smooth i)
  simp only [Pi.mul_apply, mul_assoc, dot_mul (C.smooth i i) (f.smooth i)] at hh
  rw [integral_add hs he] at hh
  exact hh

theorem green :
    C.integral (fun i z => f.val i z * hessian Radial.J (g.val i) 1 Complex.I z) =
      (4 * π)⁻¹ * C.pairing f g := by
  unfold pairing integral
  simp_rw [C.local_green f g]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, C.cancel f g, add_zero]

theorem pairing_swap : C.pairing f g = C.pairing g f := by
  unfold pairing integral
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  unfold dot
  ring

end Cover

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
