import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceKernel

/-! The vertical log curvature of the moving smooth-fibre kernel. -/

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
variable {d e : ℕ} {p : Model d × ℂ} {f : Model d × ℂ → Model e}
    {w : Model e → ℝ}
local notation "J" => Hermitian.J d
local notation "K" => prodJ (J)
local notation "u" => ver (Model d) 1
local notation "v" => ver (Model d) Complex.I

theorem native_positive {W : Model d × ℂ → ℝ}
    (hw : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ W q) (h : LeafGauge W p) :
    hessian K W u v p = Real.exp (nativeLog W p) / π := by
  obtain ⟨a, b, c, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := extend_germ hw
  have ht : Tendsto (fun z => (p.1, z)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hc := leaf_coefficient (p := p) (a := a) (b := b) (c := c) hg (by
    filter_upwards [he, ht.eventually hg'] with z hz hv
    rw [show g (p.1, z) = _ from hv]
    exact hz)
  rw [← total_germ hg', leaf_reading hw he, ← hc, mul_div_assoc,
    mul_div_cancel₀ _ Real.pi_ne_zero]
  rfl

theorem vertical_pull_native (hf : AnalyticAt ℂ f p)
    (hw : ∀ᶠ q in 𝓝 (f p), ContDiffAt ℝ ∞ w q) (h : LeafGauge (w ∘ f) p) :
    hessian (Hermitian.J e) w (fderiv ℝ f p u) (fderiv ℝ f p v) (f p) =
      Real.exp (nativeLog (w ∘ f) p) / π := by
  have hd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q :=
    hf.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
  have hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (w ∘ f) q :=
    ((hf.continuousAt.eventually hw).and hd).mono fun _ hy => hy.1.comp _ hy.2
  rw [← native_positive hh h]
  symm
  apply Relative.local_pull (f := w ∘ f) EventuallyEq.rfl hh.self_of_nhds hw hd
  filter_upwards [hf.eventually_analyticAt] with q hq b
  rw [hq.differentiableAt.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ f q) Complex.I b

theorem vertical_smooth_hessian {W : Model d × ℂ → ℝ} (h : ContDiffAt ℝ ∞ W p) :
    ContDiffAt ℝ ∞ (hessian K W u v) p := by
  have hs (a : Model d × ℂ) {F : Model d × ℂ → ℝ} (ha : ContDiffAt ℝ ∞ F p) :
      ContDiffAt ℝ ∞ (dir a F) p :=
    (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact contDiffAt_const.mul ((hs _ (hs _ h)).sub (hs _ (hs _ h)))

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
