import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowReadsArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusCurrent

/-! The leaf density is read in a geometric parametrization in any regular slice. -/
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
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)


open Variation Physical.Holonomy.Goldman.Periods.Filling Surface.Sphere
local notation "A₁" y:max => above (hr := h₄) (j := i) (x := y)

theorem actual_leaf (hy : y ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i y).prestable.projection]
    (h : S.RegularSlice R₄ hx D₄ (atlas h₄) (atlas h₅) y)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hl : AnalyticAt ℂ (L) (y, z))
    (hp : ∀ᶠ p in 𝓝 (y, z),
      Patch.observes (j := i) (forget h₄) (D).i ((L) p) p.1 ((H) p))
    (ho : ∀ᶠ p in 𝓝 (y, z), offSection hx S k p)
    : ∃ f : ℂ → Surface h₄ (Y'),
      (∀ᶠ u in 𝓝 z, (A₁ y) (f u) = (H) (y,u)) ∧
      ReadsArea (develop h₄ U₄ (Y') ∘ f) z (leafLog (markedMetric h₄) hx S k (y,z)) := by
  obtain ⟨T⟩ := disk_system h₄ ((domains h₄).curve i y)
  obtain ⟨r, hδ, hδ'⟩ := leaf_centre h hy T k hz ho.self_of_nhds
  let δ := h.sliceChange hy T k r
  have hv := observed_valid hp.self_of_nhds ho.self_of_nhds
  have ha : AnalyticAt ℂ δ z := h.analytic hy T k r hδ
  have hn : deriv δ z ≠ 0 := by
    have hh : (fderiv ℝ δ z).det ≠ 0 := h.jacobian hy T k r hδ
    have hm : |(fderiv ℝ δ z).det| = Complex.normSq (deriv δ z) := by
      rw [ha.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant]
      rfl
    exact Complex.normSq_pos.mp (hm ▸ abs_pos.mpr hh)
  have ht := ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T k r hδ).1
  have he := (leaf_read_frame (markedMetric h₄) U₄ hx S k (fun _ _ _ => rfl) (T.patch r)
    δ ha hn
    ht hδ' hl hv (leaf_arrow h hy T k r hδ hp)).1
  let f := parametrization h₄ (T.disk r) ∘ δ
  refine ⟨f, ?_, ?_⟩
  · filter_upwards [h.transfer_near hy T k r hδ,
      ha.continuousAt.eventually (isOpen_ball.eventually_mem ht)] with v hv hv'
    unfold f above
    rw [Function.comp_apply, param_point h₄ _ hv']
    exact hv.symm
  rw [he]
  obtain ⟨b,hb⟩ := regular_area (uniformized_disk h₄ (develop h₄ U₄ (Y')) (T.disk r) ht)
    (hyperbolic_ordinary h₄ U₄ (T.disk r) ht hδ')
  refine read_reparam (g := develop h₄ U₄ (Y') ∘ parametrization h₄ (T.disk r))
    ?_ ha hn EventuallyEq.rfl
  exact ⟨b, hb.self_of_nhds.2.2.1, hb.mono fun _ hw => ⟨hw.1.differentiableAt, hw.2.2.2.2⟩⟩

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
