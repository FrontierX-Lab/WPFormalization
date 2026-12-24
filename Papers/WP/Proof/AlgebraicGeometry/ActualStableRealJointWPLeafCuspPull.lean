import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafSection

/-! The complete cusp logarithm and its exact holomorphic coordinate law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary


open Physical.Liouville Relative
variable {d : ℕ}
local notation "B" => Model d × ℂ
local notation "J" => Hermitian.J d
local notation "K" => prodJ (J)
local notation "u" => ver (Model d) 1
local notation "v" => ver (Model d) Complex.I
variable {z : ℂ} {φ : Model d × ℂ → ℝ} {p : Model d × ℂ}

variable {W : Model d × ℂ → ℝ}
local notation "Z" => (ver (Model d) 1, ver (Model d) Complex.I)

theorem complete_pull {f g : ℂ → ℝ} {δ : ℂ → ℂ}
    (hd : AnalyticAt ℂ δ z) (hn : deriv δ z ≠ 0)
    (hf : CompleteCusp f (δ z)) (hg : g z = 0)
    (he : ∀ᶠ w in 𝓝[≠] z, g w = f (δ w) + Real.log (Complex.normSq (deriv δ w))) :
    CompleteCusp g z := by
  obtain ⟨_, a, ha, he'⟩ := hf
  have hb := ha.1.comp hd
  have hc : deriv (a ∘ δ) z ≠ 0 := by
    rw [deriv_comp z ha.1.differentiableAt hd.differentiableAt]
    exact mul_ne_zero ha.2.2 hn
  have ht := hd.differentiableAt.hasDerivAt.tendsto_nhdsNE hn
  refine ⟨hg, a ∘ δ, ⟨hb, ha.2.1, hc⟩, ?_⟩
  filter_upwards [he, ht.eventually he', hd.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hd.deriv.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
    (hd.continuousAt.eventually ha.1.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hd.continuousAt.eventually (ha.1.deriv.continuousAt.eventually_ne ha.2.2)).filter_mono
      nhdsWithin_le_nhds] with w hw hw' h₁ h₂ h₃ h₄
  rw [hw, hw', cuspLog, cuspLog, deriv_comp w h₃.differentiableAt h₁.differentiableAt,
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h₄) (norm_ne_zero_iff.mpr h₂),
    Complex.normSq_eq_norm_sq, Real.log_pow, Function.comp_apply]
  push_cast
  ring

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
