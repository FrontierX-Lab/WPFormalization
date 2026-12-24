import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeGauge

/-! The symbol potential in local holomorphic coordinates. The difference
between the fibre height and the logarithmic potential is a log norm of
the finite, nowhere vanishing evaluation product in the denominator. -/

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

theorem complex_square (v : Model d) : Hermitian.J d (Hermitian.J d v) = -v := by
  change Complex.I • Complex.I • v = -v
  rw [← mul_smul, Complex.I_mul_I, neg_one_smul]

structure Symbol (h : Model d → ℝ) (p : Model d) where
  Index : Type
  finite : Fintype Index
  cover : letI := finite
          Cover Index (Hermitian.J d) p
  first : letI := finite
          Field cover
  second : letI := finite
           Field cover
  curvature : letI := finite
              Curvature cover
  separate : letI := finite
             cover.Separate first curvature second
  incoming : Model d → ℂ
  analytic : AnalyticAt ℂ incoming p
  nonzero : incoming p ≠ 0
  energy : letI := finite
           ∀ᶠ y in 𝓝 p, cover.height first curvature second complex_square y =
             h y + Real.log (Complex.normSq (incoming y))

namespace Symbol

variable (S : Symbol h p) (u v : Model d)

def integral : ℝ :=
  letI := S.finite
  ∑ i, ∫ z, S.cover.square S.curvature u v i z

theorem integrable (i : S.Index) :
    letI := S.finite
    Integrable (S.cover.square S.curvature u v i) := by
  let _ := S.finite
  exact S.cover.integrable_square S.first S.curvature u v S.second complex_square S.separate i

theorem projection (hh : ContDiffAt ℝ ∞ h p) :
    hessian (Hermitian.J d) h u v p = S.integral u v := by
  let _ := S.finite
  exact (gauge hh S.analytic S.nonzero S.energy u v).symm.trans
    (S.cover.push_square S.first S.curvature u v S.second complex_square S.separate)

end Symbol

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
