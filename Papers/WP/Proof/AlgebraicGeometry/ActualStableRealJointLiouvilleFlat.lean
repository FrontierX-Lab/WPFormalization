import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleMatrix

/-! Flatness of the hyperbolic real connection, proved directly from the curvature equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman


def frameX (z : E × E) (φ : E → ℝ) (x : E) : Mat :=
  sl (root φ x) ((-1 / 4) * dir z.2 φ x)

def frameY (z : E × E) (φ : E → ℝ) (x : E) : Mat :=
  sl (Complex.I * root φ x) ((1 / 4) * dir z.1 φ x)

def flat (z : E × E) (φ : E → ℝ) (x : E) : Prop :=
  partialMat z.1 (frameY z φ) x - partialMat z.2 (frameX z φ) x +
    (frameX z φ x * frameY z φ x - frameY z φ x * frameX z φ x) = 0

variable {z : E × E} {x : E} {φ : E → ℝ}

theorem dir_const_mul (h : ContDiff ℝ ∞ φ) (c : ℝ) (u x : E) :
    dir u (fun y => c * φ y) x = c * dir u φ x := by
  exact congrArg (fun F : E →L[ℝ] ℝ => F u)
    (((h.differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv)

theorem equation_real (h : ContDiff ℝ ∞ φ) (he : Equation z (asComplex φ) x) :
    dir z.1 (dir z.1 φ) x + dir z.2 (dir z.2 φ) x = 4 * Real.exp (φ x) := by
  have hh := he.2.2.self_of_nhds
  rw [show z = (z.1,z.2) from rfl,expansion he.smooth,
    rd_comm z.1 z.2 he.smooth,sub_self,mul_zero,add_zero,area_ofReal] at hh
  simp only [rd_real_twice h] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm]
  exact (div_eq_iff (by norm_num : (4 : ℂ) ≠ 0)).mp hh

theorem frame_flat (h : ContDiff ℝ ∞ φ) (he : Equation z (asComplex φ) x) : flat z φ x := by
  have hr := root_smooth (x := x) h.contDiffAt
  have hs (c : ℝ) (v : E) : ContDiffAt ℝ ∞ (fun y => c * dir v φ y) x :=
    contDiffAt_const.mul (smooth_dir h v).contDiffAt
  unfold flat frameX frameY
  rw [partial_sl (contDiffAt_const.mul hr) (hs _ _),partial_sl hr (hs _ _),
    rd_const_mul hr, root_deriv h.contDiffAt, root_deriv h.contDiffAt,
    dir_const_mul (smooth_dir h _),dir_const_mul (smooth_dir h _),sl_sub,bracket,sl_add]
  rw [← sl_zero]
  apply congrArg₂ sl
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [root,asComplex,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.neg_im,Complex.I_im,Complex.neg_re,
    Complex.I_re]
  linear_combination (equation_real h he) / 4 - scale_sq (φ x)

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
