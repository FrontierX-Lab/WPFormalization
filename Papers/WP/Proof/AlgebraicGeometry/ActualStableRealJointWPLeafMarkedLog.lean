import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedMove


/-! Equality of moving leaf and calibrated Poincaré metrics. -/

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

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄

local notation "V₄" => RealModel (WP.dimension 0 4)
local notation "c₄" => complexify (WP.dimension 0 4)
local notation "J₄" => Hermitian.J (WP.dimension 0 4)
local notation "W₄" => Deck (Subtype.val (actualWPReference 0 4 h₄))
variable {i : Index (families h₄)} {u : RealModel (WP.dimension 0 4)}
local notation "Y" => Pieces.curve (domains h₄) i (c₄ u)
variable [Smooth ((domains h₄).curve i (complexify (WP.dimension 0 4) u)).prestable.projection]
    (flow : MarkedFlow i u)
    (hx : complexify (WP.dimension 0 4) u ∈ (domains h₄ i).coordinates.domain)
    (S : Forget.Fibre.System (forget h₄)
      ((domains h₄).curve i (complexify (WP.dimension 0 4) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog fourMetric hx S k
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

theorem calibrated_leaf (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (he : parametrization h₄ (S.disk k) z = loc h₄ (Y) false (flow.affineDisk 0)) :
    ∃ b : B → ℂ, AnalyticAt ℂ b (c₄ u, z) ∧ b (c₄ u, z) = 0 ∧
      (∀ᶠ p in 𝓝 (c₄ u, z), RegularMap (flow.plane ∘ leafMove b) p) ∧
      φ₄ =ᶠ[𝓝 (c₄ u, z)] poincareLog (flow.plane ∘ leafMove b) := by
  have ho (j) : (S.disk k).point z ≠ (Y).prestable.marks j := by
    intro h
    apply flow.affine_free 0 j
    rw [← he]
    exact Surface.ext ((param_point h₄ (S.disk k)
      (ball_subset_ball (S.disk k).small_lt.le hz)).trans h)
  obtain ⟨ha, hd⟩ := flow.affine_regular (mem_ball_self one_pos)
  obtain ⟨b, hb, h₀, hn, hs⟩ := fourth_affine_sheet hx S k hz ho ha hd he
  have ht : Tendsto (leafMove b) (𝓝 (c₄ u, z)) (𝓝 (c₄ u, (0 : ℂ))) := by
    have h : AnalyticAt ℂ (leafMove b) (c₄ u, z) := analyticAt_fst.prod hb
    have h' : leafMove b (c₄ u, z) = (c₄ u, 0) := Prod.ext rfl h₀
    exact h' ▸ h.continuousAt
  refine ⟨b, hb, h₀, ?_, ?_⟩
  · filter_upwards [leafMove_near hb hn, ht.eventually flow.disk] with p hp hg
    exact (leafMove_regular hp.1 hp.2 hg).1
  filter_upwards [leafMove_near hb hn, ht.eventually flow.disk, hs,
    ht.eventually (flow.affine_reads U₄)] with p hp hg hr hf
  obtain ⟨hs', hr⟩ := hr
  obtain ⟨_, hf⟩ := hf
  have hδ : AnalyticAt ℂ (fibreMap b p) p.2 := hp.1.comp (analyticAt_const.prod analyticAt_id)
  rw [(leafMove_regular (g := flow.plane) hp.1 hp.2 hg).2]
  exact hr.unique (read_reparam hf hδ hp.2 (EventuallyEq.rfl))


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
