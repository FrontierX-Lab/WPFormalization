import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCutoffGreen

/-! The radial regularization at an arbitrary point has the translated divisor density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

theorem dd_shift (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (a z : ℂ) :
    dd (fun w => f (w - a)) z = dd f (z - a) := by
  let l : ℂ → ℂ := fun w => w - a
  have hl : ContDiff ℝ ∞ l := contDiff_id.sub contDiff_const
  have hd (w : ℂ) : fderiv ℝ l w = ContinuousLinearMap.id ℝ ℂ :=
    ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const a).fderiv
  exact (Relative.pull (J := Radial.J) (F := l) (p := z) EventuallyEq.rfl
    (hf.comp hl) hf (Eventually.of_forall fun _ => hl.contDiffAt)
    (Eventually.of_forall fun w v => by rw [hd];rfl) 1 Complex.I).trans
      (by rw [hd];rfl)

def shifted (R : ℝ) (a z : ℂ) := Radial.trunc R (‖z - a‖ ^ 2)

variable {R : ℝ} (hR : 0 < R) (a : ℂ)
include hR

theorem shifted_smooth : ContDiff ℝ ∞ (shifted R a) :=
  ((Radial.trunc_smooth hR).comp (contDiff_norm_sq ℂ)).comp (contDiff_id.sub contDiff_const)

theorem shifted_dd (z : ℂ) :
    dd (shifted R a) z = -Radial.zeroForm R (z - a) ![1, Complex.I] := by
  have hf : ContDiff ℝ ∞ (fun w : ℂ => Radial.trunc R (‖w‖ ^ 2)) :=
    (Radial.trunc_smooth hR).comp (contDiff_norm_sq ℂ)
  unfold shifted
  rw [dd_shift _ hf]
  simp only [Radial.zeroForm,Radial.localForm,ContinuousAlternatingMap.neg_apply,neg_neg,dd]
  exact (dc_two Radial.J hf.contDiffAt _ _).symm

theorem shifted_log {z : ℂ} (h : R ≤ ‖z - a‖) :
    shifted R a z = Real.log (Complex.normSq (z - a)) := by
  rw [shifted,Complex.normSq_eq_norm_sq,Radial.trunc_log hR]
  have hsq : R ^ 2 ≤ ‖z - a‖ ^ 2 := pow_le_pow_left₀ hR.le h 2
  linarith [sq_pos_of_pos hR]

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
