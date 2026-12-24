import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreAreaFrame

/-! Recover the holomorphic upper transition, also for a recentered disk. -/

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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable {C : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    [Smooth C.prestable.projection] (D : Patch (forget hr) C)
    (U : UniformizesCurves hr) {z : ℂ}
local notation "A" => Deligne.Adjunction.atlas C
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A) q)
local notation "Q₁" => domains hr₁
local notation "sq" => hyperbolicSquare hr U D.i ∘ D.a

theorem square_arrow (E : Patch (forget hr) C) (t : ℂ → ℂ) (ht : AnalyticAt ℂ t z)
    (hz : z ∈ Metric.ball (0 : ℂ) D.disk.r) (hu : t z = 0)
    (ho : ∀ j, E.disk.point 0 ≠ C.prestable.marks j)
    (he : ∀ᶠ w in 𝓝 z, D.disk.point w = E.disk.point (t w)) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a z ∧ a z ≠ 0 ∧ ∀ᶠ w in 𝓝 z,
      (sq) w = Complex.normSq (a w) * hyperbolicSquare hr U E.i (E.a (t w)) := by
  have h₀ : t z ∈ Metric.ball (0 : ℂ) E.disk.r := hu.symm ▸ Metric.mem_ball_self E.disk.pos
  have hf := D.analytic z (Metric.ball_subset_closedBall hz)
  have hg := (E.analytic (t z) (Metric.ball_subset_closedBall h₀)).comp ht
  have hv := (Metric.isOpen_ball.eventually_mem hz).and
    (ht.continuousAt.eventually (Metric.isOpen_ball.eventually_mem h₀))
  have hi := ((select hr).choose D.i).inside (D.lands z)
  have hj := ((select hr).choose E.i).inside (E.lands (t z))
  have hh : ∀ᶠ w in 𝓝 z, Nonempty ((Q₁).curve D.i (D.a w) ⟶ (Q₁).curve E.i (E.a (t w))) := by
    filter_upwards [he, hv] with w hw hw'
    have hc := Metric.ball_subset_closedBall hw'.1
    have hc' := Metric.ball_subset_closedBall hw'.2
    let B := Vertical.overPoint (forget hr) D.i D.u (D.lands w) (D.projects w hc)
    let H := Vertical.overPoint (forget hr) E.i E.u (E.lands (t w)) (E.projects _ hc')
    have hb : B.point = H.point := (D.position w hc).trans (hw.trans (E.position _ hc').symm)
    obtain ⟨a, _, _⟩ := (B.point_iff H).mp hb
    exact ⟨a⟩
  obtain ⟨a, ha, hb, hc, hd⟩ := arrow_germ_total R₁ hf hg hi hj hh
  let χ := (Pieces.line R₁ 0).changeFrame a
  have hχ : AnalyticAt ℂ χ (D.a z) := change_holomorphic R₁ 0 a (D.a z) hc
  refine ⟨χ ∘ D.a, hχ.comp hf, (Pieces.line R₁ 0).nonzero a _ hc, ?_⟩
  filter_upwards [he, hv, hd, hf.continuousAt.eventually (a.branch.change.open_source.eventually_mem
    hc)] with w hw hw' hq hl
  have hm : ∀ j, D.disk.point w ≠ C.prestable.marks j := by
    intro j h
    have hs := E.isolated _ (Metric.ball_subset_closedBall hw'.2) j (hw.symm.trans h)
    exact ho j (by rw [← hs]; exact hw.symm.trans h)
  have hk := patch_valid D hw'.1 hm
  rw [← ha] at hk
  have hs := square_compatible hr U a (D.a w) hl hk
  change a.branch.change (D.a w) = E.a (t w) at hq
  rw [Function.comp_apply, ← ha, ← hb, ← hq]
  exact hs

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
