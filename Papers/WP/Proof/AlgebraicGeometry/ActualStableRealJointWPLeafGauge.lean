import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCentre

/-! Vertical Chern recovery from holomorphic frames varying independently on each fibre. -/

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

def LeafGauge (W : B → ℝ) (p : B) : Prop :=
  ∃ (a : ℂ → ℝ) (b c : ℂ → ℂ), ∀ᶠ w in 𝓝 p.2,
    ContDiffAt ℝ ∞ a w ∧ AnalyticAt ℂ b w ∧ PullMetric (a w) b w ∧
      AnalyticAt ℂ c w ∧ c w ≠ 0 ∧
        W (p.1, w) = Real.log (Complex.normSq (c w) / (2 * Real.exp (a w)))

def nativeLog (W : B → ℝ) (p : B) : ℝ :=
  Real.log (π * hessian (product (J)) W u v p)

theorem leaf_coefficient (hw : ContDiff ℝ ∞ W) {a : ℂ → ℝ} {b c : ℂ → ℂ}
    (he : ∀ᶠ w in 𝓝 p.2,
      ContDiffAt ℝ ∞ a w ∧ AnalyticAt ℂ b w ∧ PullMetric (a w) b w ∧
      AnalyticAt ℂ c w ∧ c w ≠ 0 ∧
        W (p.1, w) = Real.log (Complex.normSq (c w) / (2 * Real.exp (a w)))) :
    π * hessian (product (J)) W u v p = Real.exp (a p.2) := by
  let α : B → ℂ := Prod.snd
  have hα : AnalyticAt ℂ α p := analyticAt_snd
  have hα' : ∀ q, ContDiffAt ℝ ∞ α q := fun _ => contDiffAt_snd
  have ht := hα.continuousAt.tendsto
  obtain ⟨g, hg, hg'⟩ := extend_germ (p := p) (f := a ∘ α)
    ((ht.eventually he).mono fun _ h => h.1.comp _ (hα' _))
  have hp : HalfPlaneMetric g p := by
    refine ⟨b ∘ α, ?_⟩
    filter_upwards [hg', ht.eventually he] with y hy hy'
    rw [hy]
    exact ⟨(hy'.2.1.contDiffAt.restrict_scalars ℝ).comp _ (hα' _), hy'.2.2.1⟩
  let f : B → ℝ := fun y => W (p.1, y.2)
  have hf : ContDiff ℝ ∞ f := hw.comp (contDiff_const.prodMk contDiff_snd)
  obtain ⟨_, _, _, hc, hn, _⟩ := he.self_of_nhds
  have hv := logarithmic_area hg hp hf (hc.comp hα) hn (by
    filter_upwards [hg', ht.eventually he] with y hy hy'
    rw [hy]
    exact hy'.2.2.2.2.2)
  have heq : hessian (product (J)) W u v p = hessian (K) f u v p :=
    (Relative.restrict_hessian p.1 (J) hw p.2).symm.trans
      (Relative.restrict_hessian p.1 (J) hf p.2)
  rw [heq, hv, hg'.self_of_nhds, mul_div_cancel₀ _ Real.pi_ne_zero]
  rfl

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
