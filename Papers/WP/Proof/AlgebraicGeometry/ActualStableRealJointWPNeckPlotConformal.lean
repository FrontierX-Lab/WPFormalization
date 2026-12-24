import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheet

/-! Analytic injective plots give actual local coordinates after uniformization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0



open Metric IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

theorem plot_conformal {C : StableMarkedCurveFamily k₀ g n}
    [Smooth C.prestable.projection]
    {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (e : UniformizedBy h C ρ) {r : ℝ} (p : ℂ → Point C.prestable.curve)
    (hp : ∀ z, p z ≫ C.prestable.projection = 𝟙 _) (hi : Set.InjOn p (ball (0 : ℂ) r))
    (ha : ∀ z ∈ ball (0 : ℂ) r, Brody.Plot p z) (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
    Conformal (markedImage ρ) (fun w => e.choose ⟨p w,hp w⟩) z := by
  let G : ℂ → Surface h C := fun w => ⟨p w,hp w⟩
  let f := e.choose ∘ G
  have hd (w) (hw : w ∈ ball (0 : ℂ) r) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f w :=
    ((e.choose.contMDiff _).of_le (by simp)).comp w (plot_smooth h C G (ha w hw))
  have hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f z :=
    removable_at z f (hd z hz).continuousAt
      (((isOpen_ball.eventually_mem hz).mono hd).filter_mono nhdsWithin_le_nhds)
  let b := chartAt ℂ (f z)
  let q := b ∘ f
  have hb : f z ∈ b.source := mem_chart_source ℂ (f z)
  have hu := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (chart_mem_maximalAtlas (f z)) hb
  have hq : AnalyticAt ℂ q z := (hu.comp z hf).contDiffAt.analyticAt
  have hn : deriv q z ≠ 0 := by
    apply Uniformization.deriv_ne_zero_of_injOn hq
      (inter_mem (isOpen_ball.mem_nhds hz) (hf.continuousAt (b.open_source.mem_nhds hb)))
    intro x hx y hy eq
    exact hi hx.1 hy.1 (congrArg Surface.point (e.choose.injective (b.injOn hx.2 hy.2 eq)))
  let l := HasStrictDerivAt.localInverse q (deriv q z) z hq.hasStrictDerivAt hn
  have hl : AnalyticAt ℂ l (q z) := hq.analyticAt_localInverse hn
  refine ⟨hf,l ∘ b,?_,hq.hasStrictDerivAt.eventually_left_inverse hn⟩
  have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω l (b (f z)) := hl.contDiffAt.contMDiffAt
  exact ht.comp (f z) hu

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
