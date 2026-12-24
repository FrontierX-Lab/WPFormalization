import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleHalfPlane

/-! The curvature form descends under changes of frame by pluriharmonic functions. -/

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

open WP.Geometry.Cohomology
open Relative


variable {f g : E → ℝ} {p : E} {J : E →L[ℝ] E}

theorem hessian_opposite (J : E → E) (f : E → ℝ) (u v p : E) :
    hessian J (-f) u v p = -hessian J f u v p := by
  have he (a : E) (h : E → ℝ) : dir a (-h) = -dir a h := by
    funext y
    simp [dir,fderiv_neg]
  simp only [hessian,he,Pi.neg_apply]
  ring

theorem hessian_sum_pair (J : E → E) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (u v p : E) :
    hessian J (f + g) u v p = hessian J f u v p + hessian J g u v p := by
  simp only [hessian,dir_add hf hg,dir_add (smooth_dir hf _) (smooth_dir hg _),Pi.add_apply]
  ring

theorem conjugate_harmonic (J : E → E) (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ y in 𝓝 p, ∀ v, dir (J v) f y = dir v g y) (u v : E) :
    hessian J f u v p = 0 := by
  have h₁ (a b : E) : dir a (dir (J b) f) p = dir a (dir b g) p := by
    have ht : dir (J b) f =ᶠ[𝓝 p] dir b g := he.mono fun _ h => h b
    exact congrArg (fun L : E →L[ℝ] ℝ => L a) ht.fderiv_eq
  have h₂ := rd_comm u v (asComplex_smooth (x := p) hg.contDiffAt)
  rw [rd_real_twice hg,rd_real_twice hg] at h₂
  rw [hessian,h₁,h₁,Complex.ofReal_injective h₂,sub_self,mul_zero]

def Gauge (J : E →L[ℝ] E) (f g : E → ℝ) (F : E → E) (p : E) : Prop :=
  ∃ a b : E → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
    f + a =ᶠ[𝓝 p] g ∘ F ∧ ∀ᶠ y in 𝓝 p, ∀ v, dir (J v) a y = dir v b y

theorem gauge_pull {F : E → E} (h : Gauge J f g F p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F y)
    (hc : ∀ᶠ y in 𝓝 p, ∀ v, fderiv ℝ F y (J v) = J (fderiv ℝ F y v)) (u v : E) :
    hessian J f u v p = hessian J g (fderiv ℝ F p u) (fderiv ℝ F p v) (F p) := by
  obtain ⟨a,b,ha,hb,hq,he⟩ := h
  have hs : ContDiff ℝ ∞ (f + a) := hf.add ha
  rw [← Relative.pull hq hs hg hd hc,hessian_sum_pair _ hf ha,conjugate_harmonic _ hb he,
    add_zero]

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
