import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSquarePotential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Exact complex Hessians are closed and of type (1,1). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → E} {A B : Two E} {f : E → ℝ}

theorem twice (hf : ContDiff ℝ ∞ f) (u v x : E) :
    dir u (dir v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.contDiffAt.fderiv_right (by simp)
  have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    (hd.differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) he.fderiv

theorem symmetry (hf : ContDiff ℝ ∞ f) (u v x : E) :
    dir u (dir v f) x = dir v (dir u f) x := by
  rw [twice hf, twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) u v

theorem hessian_closed (hJ : ∀ u, J (J u) = -u) (hf : ContDiff ℝ ∞ f) :
    Closed J (hessian J f) where
  smooth u v := contDiff_const.mul ((smooth_dir (smooth_dir hf _) _).sub
    (smooth_dir (smooth_dir hf _) _))
  type u v := by
    funext x
    unfold hessian
    simp only [hJ, twice hf, map_neg]
    have hs := hf.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
    rw [hs (J u) v, hs (J v) u]
    ring
  closed u v w x := by
    have hh (a b : E) : hessian J f a b =
        dir a (dc1 J f b) - dir b (dc1 J f a) := by
      funext z
      simp only [Pi.sub_apply, dir_dc1 hf, hessian, mul_sub]
    have hd (a : E) : ContDiff ℝ ∞ (dc1 J f a) :=
      contDiff_const.mul (smooth_dir hf _)
    have he (a b c : E) : dir a (hessian J f b c) x =
        dir a (dir b (dc1 J f c)) x - dir a (dir c (dc1 J f b)) x := by
      rw [hh]
      unfold dir
      exact congrArg (fun L : E →L[ℝ] ℝ => L a)
        (fderiv_sub ((smooth_dir (hd _) _).differentiable (by simp) x)
          ((smooth_dir (hd _) _).differentiable (by simp) x))
    rw [he, he, he, symmetry (hd w) u v, symmetry (hd v) u w, symmetry (hd u) v w]
    ring

theorem Closed.sub (h : Closed J A) (k : Closed J B) : Closed J (A - B) where
  smooth u v := (h.smooth u v).sub (k.smooth u v)
  type u v := by simp [h.type, k.type]
  closed u v w x := by
    have hh (i j z : E) :
        dir i ((A - B) j z) x = dir i (A j z) x - dir i (B j z) x := by
      exact congrArg (fun L : E →L[ℝ] ℝ => L i)
        (fderiv_sub ((h.smooth j z).differentiable (by simp) x)
          ((k.smooth j z).differentiable (by simp) x))
    rw [hh, hh, hh]
    linear_combination h.closed u v w x - k.closed u v w x

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
