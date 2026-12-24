import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSmoothPush
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSymbol

/-! Smoothness and the projection formula are consequences of the local
formula for the symbol. Neither is required as an additional hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {d : ℕ} {p : Model d} {h : Model d → ℝ}

namespace Symbol

theorem smooth (S : Symbol h p) : ContDiffAt ℝ ∞ h p := by
  let _ := S.finite
  have hg := S.cover.height_smooth S.first S.curvature S.second complex_square
  have hs : ContDiffAt ℝ ∞ S.incoming p := (S.analytic.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun y => Complex.normSq (S.incoming y)) p := by
    simp only [Complex.normSq_eq_norm_sq]
    exact hs.norm_sq ℂ
  apply (hg.contDiffAt.sub (hq.log (Complex.normSq_pos.mpr S.nonzero).ne')).congr_of_eventuallyEq
  filter_upwards [S.energy] with y hy
  exact (eq_sub_iff_add_eq.mpr hy.symm)

theorem hessian_eq (S : Symbol h p) (u v : Model d) :
    hessian (Hermitian.J d) h u v p = S.integral u v :=
  S.projection u v S.smooth

end Symbol

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
