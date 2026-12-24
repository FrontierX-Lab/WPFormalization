import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafEquation

/-! Biholomorphic changes of developed leaf coordinates in a varying family. -/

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

theorem leaf_pullback {δ b c : ℂ → ℂ} {a : ℂ → ℝ}
    (hd : AnalyticAt ℂ δ p.2) (hn : deriv δ p.2 ≠ 0)
    (hc : AnalyticAt ℂ c p.2) (hc' : c p.2 ≠ 0)
    (ha : ∀ᶠ w in 𝓝 (δ p.2), ContDiffAt ℝ ∞ a w ∧ AnalyticAt ℂ b w ∧ PullMetric (a w) b w)
    (he : ∀ᶠ w in 𝓝 p.2,
      W (p.1, w) = Real.log (Complex.normSq (c w) / (2 * Real.exp (a (δ w))))) :
    LeafGauge W p := by
  let l (w : ℂ) := a (δ w) + Real.log (Complex.normSq (deriv δ w))
  refine ⟨l, b ∘ δ, fun w => c w * deriv δ w, ?_⟩
  filter_upwards [hd.eventually_analyticAt, hd.deriv.continuousAt.eventually_ne hn,
    hc.eventually_analyticAt, hc.continuousAt.eventually_ne hc', hd.continuousAt.eventually ha, he]
    with w hw hw' ht ht' hi hh
  have hp := Complex.normSq_pos.mpr hw'
  have hl : Real.exp (l w) = Real.exp (a (δ w)) * Complex.normSq (deriv δ w) := by
    unfold l
    rw [Real.exp_add, Real.exp_log hp]
  refine ⟨(hi.1.comp _ (hw.contDiffAt.restrict_scalars ℝ)).add
    ((Drop.norm_square hw.deriv).log hp.ne'), hi.2.1.comp hw, ?_, ht.mul hw.deriv,
    mul_ne_zero ht' hw', ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hi.2.2
    refine ⟨h₁, (hi.2.1.comp hw).differentiableAt, ?_⟩
    rw [deriv_comp w h₂ hw.differentiableAt, Complex.normSq_mul, ← h₃, hl, Function.comp_apply]
    ring
  rw [hh, Complex.normSq_mul, hl, ← mul_assoc (2 : ℝ), mul_div_mul_right _ _ hp.ne']

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
