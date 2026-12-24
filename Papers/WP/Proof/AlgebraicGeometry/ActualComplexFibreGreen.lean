import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreIntegralWedge

/-! Integration by parts on the whole complex coordinate disk with a compact test.
Only the first factor has to vanish near the chart boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E × ℂ → ℝ} (x : E)

local notation "a" => ver E 1
local notation "b" => ver E Complex.I

theorem Test.mul_right (hf : Test f) (hg : ContDiff ℝ ∞ g) : Test (f * g) :=
  ⟨hf.smooth.mul hg, hf.compact.mul_right⟩

theorem green_single (hf : Test f) (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    push (f * dir (ver E v) g) x = -push (dir (ver E v) f * g) x := by
  have h := push_vertical x (hf.mul_right hg) v
  change push (dir (ver E v) (f * g)) x = 0 at h
  have he : dir (ver E v) (f * g) = dir (ver E v) f * g + f * dir (ver E v) g :=
    funext (dir_mul hf.smooth hg _)
  rw [he, push_add x ((hf.partialD _).mul_right hg) (hf.mul_right (smooth_dir hg _))] at h
  exact eq_neg_of_add_eq_zero_right h

def gradient (f g : E × ℂ → ℝ) :=
  dir a f * dir a g + dir b f * dir b g

theorem vertical_hessian {J : E → E} (h₀ : J 0 = 0) (p : E × ℂ) :
    hessian (product J) g a b p =
      -(4 * π)⁻¹ * (dir a (dir a g) p + dir b (dir b g) p) := by
  have ha : product J a = b := Prod.ext h₀ (mul_one _)
  have hb : product J b = -a := Prod.ext (h₀.trans neg_zero.symm) Complex.I_mul_I
  have he : dir (-a) g = -dir a g := funext fun _ => map_neg _ _
  rw [hessian, ha, hb, he]
  unfold dir
  rw [fderiv_neg]
  simp
  ring

theorem green {J : E → E} (h₀ : J 0 = 0) (hf : Test f) (hg : ContDiff ℝ ∞ g) :
    push (f * hessian (product J) g a b) x =
      (4 * π)⁻¹ * push (gradient f g) x := by
  have he : f * hessian (product J) g a b =
      fun p => -(4 * π)⁻¹ * ((f * dir a (dir a g)) + (f * dir b (dir b g))) p := by
    funext p
    simp only [Pi.mul_apply, Pi.add_apply, vertical_hessian h₀]
    ring
  have ha := smooth_dir hg a
  have hb := smooth_dir hg b
  have hs (F : E × ℂ → ℝ) :
      push (fun p => -(4 * π)⁻¹ * F p) x = -(4 * π)⁻¹ * push F x :=
    integral_const_mul _ _
  rw [he, hs, push_add x (hf.mul_right (smooth_dir ha _)) (hf.mul_right (smooth_dir hb _)),
    green_single x hf ha, green_single x hf hb, gradient,
    push_add x ((hf.partialD a).mul_right ha) ((hf.partialD b).mul_right hb)]
  ring

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
