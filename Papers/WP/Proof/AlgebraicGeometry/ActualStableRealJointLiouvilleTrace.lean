import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleSquare

/-! Real trace form of the harmonic deformation of an oriented hyperbolic coframe. -/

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


def scale (t : ℝ) : ℝ := Real.exp (t / 2) / Real.sqrt 2

theorem scale_sq (t : ℝ) : 2 * scale t ^ 2 = Real.exp t := by
  rw [scale,div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq,← Real.exp_add,add_halves]
  ring

def sl (a : ℂ) (b : ℝ) : Mat := !![a.re, a.im-b; a.im+b, -a.re]

theorem sl_trace (a : ℂ) (b : ℝ) : Matrix.trace (sl a b) = 0 := by
  simp [sl, Matrix.trace, Fin.sum_univ_two]

theorem trace_pair (a c : ℂ) (b d : ℝ) :
    Holonomy.Goldman.trace (sl a b) (sl c d) = 4 * ((a * conj c).re - b * d) := by
  simp [Holonomy.Goldman.trace,sl,Matrix.trace,Fin.sum_univ_two]
  ring

theorem bracket (a c : ℂ) (b d : ℝ) :
    sl a b * sl c d - sl c d * sl a b =
      sl (2 * Complex.I * (b * c - d * a)) (2 * (a * conj c).im) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl] <;> ring

def beta (t : ℝ) (a w : ℂ) : Mat := sl (scale t * a * conj w) 0

def traceWedge (A B : ℂ → Mat) : ℝ :=
  Holonomy.Goldman.trace (A 1) (B Complex.I) - Holonomy.Goldman.trace (A Complex.I) (B 1)

theorem trace_beta (t : ℝ) (a b : ℂ) :
    traceWedge (beta t a) (beta t b) = -4 * Real.exp t * (a * conj b).im := by
  rw [traceWedge,beta,beta,beta,beta,trace_pair,trace_pair,← scale_sq]
  simp
  ring

def beltrami (z s : E × E) (φ : E → ℝ) (x : E) : ℂ → Mat :=
  beta (φ x) (mu z s (asComplex φ) x)

theorem trace_polarization {z : E × E} {x : E} {φ : E → ℝ}
    (h : Equation z (asComplex φ) x) (s t : E × E) :
    traceWedge (beltrami z s φ x) (beltrami z t φ x) =
      -4 * (area (asComplex φ) x * geo z s t (asComplex φ) x -
        mixed z z (geo z s t (asComplex φ)) x).im := by
  rw [beltrami,beltrami,trace_beta,← h.pairing,area_ofReal]
  conv_rhs => rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
