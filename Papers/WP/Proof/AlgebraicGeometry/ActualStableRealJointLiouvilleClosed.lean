import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleFlat

/-! The Beltrami deformation solves the actual Maurer–Cartan equation to first order. -/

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


def covariantClosed (z : E × E) (φ : E → ℝ) (B : E → ℂ → Mat) (x : E) : Prop :=
  partialMat z.1 (fun y => B y Complex.I) x - partialMat z.2 (fun y => B y 1) x +
    (frameX z φ x * B x Complex.I - B x Complex.I * frameX z φ x) -
    (frameY z φ x * B x 1 - B x 1 * frameY z φ x) = 0

variable {z : E × E} {x : E} {φ : E → ℝ}

theorem mu_harmonic (he : Equation z (asComplex φ) x) (s : E × E) :
    let m := mu z s (asComplex φ)
    dz z m x + m x * dz z (asComplex φ) x = 0 := by
  dsimp only
  rw [show dz z (mu z s (asComplex φ)) x = _ from
    (dz_comm _ _ (lift_smooth he.smooth z s)).trans (he.bar_lift s)]
  ring

theorem covariant_algebra (r p q : ℝ) (m u v : ℂ)
    (h : 2⁻¹ * u - Complex.I / 2 * v + m * (2⁻¹ * p - Complex.I / 2 * q) = 0) :
    sl (-Complex.I * ((r * p / 2 : ℂ) * m + r * u)) 0 -
    sl ((r * q / 2 : ℂ) * m + r * v) 0 +
    (sl r ((-1 / 4) * q) * sl (-Complex.I * (r * m)) 0 -
      sl (-Complex.I * (r * m)) 0 * sl r ((-1 / 4) * q)) -
    (sl (Complex.I * r) ((1 / 4) * p) * sl (r * m) 0 -
      sl (r * m) 0 * sl (Complex.I * r) ((1 / 4) * p)) = 0 := by
  rw [bracket, bracket, sl_sub,sl_add,sl_sub,← sl_zero]
  apply congrArg₂ sl
  · push_cast
    linear_combination (norm := ring_nf) -2 * Complex.I * (r : ℂ) * h
    simp [Complex.I_sq]
  simp

theorem closed_beltrami (h : ContDiff ℝ ∞ φ) (he : Equation z (asComplex φ) x) (s : E × E) :
    covariantClosed z φ (beltrami z s φ) x := by
  let m := mu z s (asComplex φ)
  let B := beltrami z s φ
  have hm : SmoothAt m x := dz_smooth (lift_smooth he.smooth z s) _
  have hr := root_smooth (x := x) h.contDiffAt
  have ht : SmoothAt (fun p => root φ p * m p) x := hr.mul hm
  have h₁ : (fun p => B p 1) = fun p => sl (root φ p * m p) 0 := by
    funext p
    simp [B,beltrami,beta,root,asComplex,m]
  have h₂ : (fun p => B p Complex.I) =
      fun p => sl (-Complex.I * (root φ p * m p)) 0 := by
    funext p
    simp only [B,beltrami,beta,root,asComplex,m,Complex.conj_I]
    rw [mul_comm _ (-Complex.I)]
  have hc := mu_harmonic he s
  dsimp only [dz] at hc
  rw [rd_real h.contDiffAt,rd_real h.contDiffAt] at hc
  unfold B at h₁ h₂
  unfold covariantClosed
  rw [h₁,h₂, partial_sl (contDiffAt_const.mul ht) contDiffAt_const,
    partial_sl ht contDiffAt_const, rd_const_mul ht,
    rd_mul hr hm,rd_mul hr hm,root_deriv h.contDiffAt,root_deriv h.contDiffAt,
    congrFun h₁ x,congrFun h₂ x]
  simp only [dir,fderiv_const_apply,_root_.zero_apply]
  exact covariant_algebra (scale (φ x)) (dir z.1 φ x) (dir z.2 φ x) (m x)
    (rd z.1 m x) (rd z.2 m x) hc

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
