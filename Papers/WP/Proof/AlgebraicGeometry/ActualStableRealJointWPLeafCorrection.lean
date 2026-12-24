import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFill

/-! Fibrewise harmonicity of the corrected log norm on the ordinary locus. -/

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

open InnerProductSpace

def leafCorrection (W : B → ℝ) (σ : Model d → ℂ) (p : B) := fillCentre (fun w =>
    W (p.1, σ p.1 + w) + nativeLog W (p.1, σ p.1 + w) + 2 * Real.log ‖w‖) p.2

theorem corrected_ordinary (σ : Model d → ℂ) (x : Model d)
    (hz : z ≠ 0) (hw : ∀ᶠ p in 𝓝 (x, σ x + z), ContDiffAt ℝ ∞ W p)
    (hg : LeafGauge W (x, σ x + z)) :
    HarmonicAt (fun w => leafCorrection W σ (x, w)) z := by
  obtain ⟨a, b, c, he⟩ := hg
  let g := fun w => σ x + w
  have hd : AnalyticAt ℂ g z := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun w => (x, g w)) (𝓝 z) (𝓝 (x, σ x + z)) :=
    tendsto_const_nhds.prodMk_nhds hd.continuousAt.tendsto
  have hc := he.self_of_nhds.2.2.2
  have hf : AnalyticAt ℂ c (g z) := hc.1
  apply fill_harmonic (c := fun w => c (g w) * w) ((hf.comp hd).mul analyticAt_id)
    (mul_ne_zero hc.2.1 hz)
  filter_upwards [hd.continuousAt.eventually he.eventually_nhds,
    ht.eventually hw.eventually_nhds] with w hw' ht' hn
  have hc' := hw'.self_of_nhds.2.2.2.2
  have hl := leaf_reading (p := (x, g w)) ht' hw'
  change W (x, g w) + nativeLog W (x, g w) + 2 * Real.log ‖w‖ = _
  rw [hc'.2, hl, log_norm_unit hc'.1, unitLog, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hc'.1) (norm_ne_zero_iff.mpr hn)]
  ring

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
