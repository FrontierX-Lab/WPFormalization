import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreFivePath

/-! Normalization of the first cotangent frame in the genuine five-point affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "C₅" => StableMarkedCurveFamily K₀ 0 5
variable (C : C₅) [Smooth C.prestable.projection]
    (A : AtMark C) (x : Retained.Chart C 0) (r : unit K₀ ≅ markedCotangent C 0)
local notation "L" => loc h₅ C false
local notation "p" => parametrization h₅ (C := C) A.D
local notation "k" => coordinate h₅ (C := C) A.D

def fiveScale : ℂ :=
  (deriv (fivePath C (atMarkDisc h₄ C)) 0 *
    (atMarkDisc h₄ C).frameValue (chart_exists C 0).some r)⁻¹

theorem fiveScale_ne : fiveScale C r ≠ 0 :=
  inv_ne_zero (mul_ne_zero (path_derivative C _) (AtMark.frame_nonzero _ _ _))

theorem fiveScale_spec :
    ∃ (A : AtMark C) (x : Retained.Chart C 0) (t : ℂ → ℂ),
      t 0 = 0 ∧ AnalyticAt ℂ t 0 ∧ deriv t 0 * A.frameValue x r = 1 ∧
        ∀ᶠ w in 𝓝 0, parametrization h₅ (C := C) A.D (t w) = loc h₅ C false (fiveScale C r * w)
          := by
  let B := atMarkDisc h₄ C
  let y := (chart_exists C 0).some
  let f (w : ℂ) := fiveScale C r * w
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.mul analyticAt_id
  have h₀ : f 0 = 0 := mul_zero _
  have hd : deriv f 0 = fiveScale C r :=
    ((hasDerivAt_id' (0 : ℂ)).const_mul _).deriv.trans (mul_one _)
  have hp : AnalyticAt ℂ (fivePath C B) (f 0) := h₀.symm ▸ path_analytic C B
  refine ⟨B, y, fivePath C B ∘ f, ?_, hp.comp hf, ?_, ?_⟩
  · rw [Function.comp_apply, h₀, path_zero]
  · rw [deriv_comp 0 hp.differentiableAt hf.differentiableAt, h₀, hd]
    have hn := path_derivative C B
    have hn' := B.frame_nonzero y r
    change deriv (fivePath C B) 0 * (deriv (fivePath C B) 0 * B.frameValue y r)⁻¹ *
      B.frameValue y r = 1
    field_simp
  have ht := hf.continuousAt.tendsto
  rw [h₀] at ht
  exact ht.eventually (path_image C B)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
