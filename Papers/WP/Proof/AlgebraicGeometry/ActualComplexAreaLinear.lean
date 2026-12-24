import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAreaArrows

/-! A local real linear coordinate multiplied by a cutoff has the prescribed
first derivative at the centre. Its square is again a cutoff weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
namespace Area

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

theorem coordinate {v : RealModel d} (hv : v ≠ 0) :
    ∃ L : RealModel d →L[ℝ] ℝ, L v ≠ 0 := by
  by_contra! h
  apply hv
  funext i
  exact h (ContinuousLinearMap.proj i)

variable (u : Cutoff P) (z : RealModel d) (L : RealModel d →L[ℝ] ℝ)

def linear (y : RealModel d) : ℝ := u.realWeight y * (L y - L z)

theorem linear_smooth : ContDiff ℝ ∞ (linear u z L) :=
  (u.smooth.comp (complexify d).contDiff).mul (L.contDiff.sub contDiff_const)

theorem linear_zero : linear u z L z = 0 := by simp [linear]

theorem linear_derivative (h : u.weight (complexify d z) = 1) :
    HasFDerivAt (linear u z L) L z := by
  have hu : DifferentiableAt ℝ u.realWeight z :=
    (u.smooth.comp (complexify d).contDiff).contDiffAt.differentiableAt (by simp)
  have he : u.realWeight z = 1 := h
  have hl : HasFDerivAt (fun y => L y - L z) L z := L.hasFDerivAt.sub_const _
  have hd := hu.hasFDerivAt.fun_mul hl
  rw [he, sub_self, zero_smul, one_smul, add_zero] at hd
  exact hd

def square : Cutoff P where
  target := u.target
  support := u.support
  compact := u.compact
  inside := u.inside
  weight x := linear u z L ((complexify d).symm x) * linear u z L ((complexify d).symm x)
  smooth := ((linear_smooth u z L).mul (linear_smooth u z L)).comp
    (complexify d).symm.contDiff
  nonneg _ := mul_self_nonneg _
  supported := by
    intro x hx
    apply u.supported
    intro h
    simp [linear, Cutoff.realWeight, h] at hx

theorem square_apply (y : RealModel d) :
    (square u z L).realWeight y = linear u z L y * linear u z L y := by
  simp [Cutoff.realWeight, square]

end Area
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
