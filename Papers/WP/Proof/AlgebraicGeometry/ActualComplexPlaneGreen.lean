import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreEnergyCancellation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSmoothDivisor

/-! Green's formula on one oriented plane chart, with compact support required
only for the first function. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

variable {f g : ℂ → ℝ}

private abbrev Z := Fin 0 → ℝ

private def lift (f : ℂ → ℝ) (p : Z × ℂ) := f p.2

private theorem smooth_lift (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lift f) :=
  hf.comp contDiff_snd

private theorem dir_lift (hf : ContDiff ℝ ∞ f) (u : ℂ) :
    dir (ver Z u) (lift f) = lift (dir u f) := by
  funext p
  have hd := (hf.differentiable (by simp) p.2).hasFDerivAt.comp
    (f := ContinuousLinearMap.snd ℝ Z ℂ) p (ContinuousLinearMap.snd ℝ Z ℂ).hasFDerivAt
  exact congrArg (fun L : Z × ℂ →L[ℝ] ℝ => L (ver Z u)) hd.fderiv

private theorem single (hf : Test f) (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    (∫ z, f z * dir v g z) = -∫ z, dir v f z * g z := by
  have ht : Test (lift f) :=
    ⟨smooth_lift hf.smooth, hf.compact.comp_homeomorph (Homeomorph.uniqueProd Z ℂ)⟩
  have he := green_single 0 ht (smooth_lift hg) v
  rw [dir_lift hg, dir_lift hf.smooth] at he
  exact he

theorem dot_green (hf : Test f) (hg : ContDiff ℝ ∞ g) :
    (∫ z, f z * hessian Radial.J g 1 Complex.I z) =
      (4 * π)⁻¹ * ∫ z, dot f g z := by
  have hh : (fun z => hessian Radial.J g 1 Complex.I z) =
      fun z => -(4 * π)⁻¹ * (dir 1 (dir 1 g) z + dir Complex.I (dir Complex.I g) z) := by
    have hs : Radial.J 1 = Complex.I := mul_one _
    have ht : Radial.J Complex.I = -1 := Complex.I_mul_I
    have he : dir (-1) g = -dir 1 g := funext fun _ => map_neg _ _
    funext p
    rw [hessian, hs, ht, he]
    unfold dir
    rw [fderiv_neg]
    simp
    ring
  have h₁ := smooth_dir hg 1
  have h₂ := smooth_dir hg Complex.I
  have hi (u : ℂ) :
      Integrable (fun z => f z * dir u (dir u g) z) :=
    (hf.smooth.mul (smooth_dir (smooth_dir hg u) u)).continuous.integrable_of_hasCompactSupport
      (hf.compact.mul_right (f' := dir u (dir u g)))
  have hj (u : ℂ) :
      Integrable (fun z => dir u f z * dir u g z) :=
    ((hf.partialD u).smooth.mul (smooth_dir hg u)).continuous.integrable_of_hasCompactSupport
      ((hf.partialD u).compact.mul_right (f' := dir u g))
  rw [show hessian Radial.J g 1 Complex.I = _ from hh]
  simp only [show ∀ z : ℂ, f z * (-(4 * π)⁻¹ *
      (dir 1 (dir 1 g) z + dir Complex.I (dir Complex.I g) z)) = -(4 * π)⁻¹ *
        (f z * dir 1 (dir 1 g) z + f z * dir Complex.I (dir Complex.I g) z) by
          intro z
          ring, dot]
  rw [integral_const_mul, integral_add (hi _) (hi _), single hf h₁, single hf h₂,
    integral_add (hj _) (hj _)]
  ring

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
