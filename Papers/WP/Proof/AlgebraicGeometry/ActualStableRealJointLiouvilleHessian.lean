import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibrePartitionGreen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleCurvature

/-! Normalization of the real Hessian and complex mixed derivative. -/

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


def asComplex (φ : E → ℝ) : E → ℂ := fun x => (φ x : ℂ)

def pair (J : E → E) (u : E) := (u, J u)

variable {φ : E → ℝ} {f : E → ℂ} {x : E}

theorem asComplex_smooth (h : ContDiffAt ℝ ∞ φ x) : SmoothAt (asComplex φ) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x h

theorem rd_real (h : ContDiffAt ℝ ∞ φ x) (v : E) :
    rd v (asComplex φ) x = dir v φ x := by
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp x
    (h.differentiableAt (by simp)).hasFDerivAt).fderiv
  exact congrArg (fun t : E →L[ℝ] ℂ => t v) hd

theorem rd_real_twice (h : ContDiff ℝ ∞ φ) (u v : E) (x : E) :
    rd u (rd v (asComplex φ)) x = dir u (dir v φ) x := by
  have he : rd v (asComplex φ) = asComplex (dir v φ) :=
    funext fun _ => rd_real h.contDiffAt _
  rw [he]
  exact rd_real (smooth_dir h v).contDiffAt _

theorem expansion (hf : SmoothAt f x) (u a v b : E) :
    mixed (u,a) (v,b) f x =
      (rd u (rd v f) x + rd a (rd b f) x +
       Complex.I * (rd u (rd b f) x - rd a (rd v f) x)) / 4 := by
  rw [mixed, dz, rd_dz _ _ hf, rd_dz _ _ hf]
  simp only [dz, mirror, rd_comm v u hf,rd_comm v a hf]
  have hm (t : E) : rd (-b) (rd t f) x = -rd b (rd t f) x := map_neg _ _
  rw [hm,hm,rd_comm b u hf,rd_comm b a hf]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem hessian_mixed (J : E → E) (h : ContDiff ℝ ∞ φ) (u v x : E) :
    hessian J φ u v x = (mixed (pair J u) (pair J v) (asComplex φ) x).im / π := by
  rw [pair,pair,expansion (asComplex_smooth h.contDiffAt)]
  simp only [rd_real_twice h, symmetry h (J u) v]
  have he : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [he, Complex.div_ofReal_im]
  simp [hessian]
  ring

theorem mixed_swap (h : ContDiff ℝ ∞ φ) (s t : E × E) (x : E) :
    mixed t s (asComplex φ) x = conj (mixed s t (asComplex φ) x) :=
  (mixed_cc (Eventually.of_forall fun _ => asComplex_smooth h.contDiffAt)
    (Eventually.of_forall fun _ => Complex.conj_ofReal _) s t).symm

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
