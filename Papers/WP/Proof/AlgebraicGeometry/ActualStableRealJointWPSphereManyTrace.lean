import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyInverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyAffineCurrent

/-! The physical current computes the fibre trace on every ordinary point of every leaf. -/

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
namespace Drop.Several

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
open Surface.Sphere.Universal
variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 (qₙ + 4)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
local notation "V₄" => RealModel (WP.dimension 0 (qₙ + 3))
local notation "c₄" => complexify (WP.dimension 0 (qₙ + 3))
local notation "J₄" => Hermitian.J (WP.dimension 0 (qₙ + 3))
local notation "W₄" => Deck (Subtype.val (actualWPReference 0 (qₙ + 3) h₄))
variable {i : Index (families (stable_count qₙ))} {u : RealModel (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains (stable_count qₙ)) i (c₄ u)
variable [Smooth ((domains (stable_count qₙ)).curve i
    (complexify (WP.dimension 0 (qₙ + 3)) u)).prestable.projection]
    (flow : Many.MarkedFlow (stable_count qₙ) i u)
    (h : Many.MarkedFlow.Control (stable_count qₙ) i flow)
    (hx : complexify (WP.dimension 0 (qₙ + 3)) u ∈ (domains (stable_count qₙ) i).coordinates.domain)
    (S : Forget.Fibre.System (forget (stable_count qₙ))
      ((domains (stable_count qₙ)).curve i (complexify (WP.dimension 0 (qₙ + 3)) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "G₄" p:max => Pieces.curve (domains (stable_count qₙ)) i (Prod.fst p)

open scoped Matrix.Norms.Elementwise

theorem lift_trace (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ j, (S.disk k).point z ≠ (Y).prestable.marks j) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b z ∧ b z ∈ ball (0 : ℂ) 1 ∧
      (∀ᶠ w in 𝓝 z, flow.projection (b w) = parametrization h₄ (S.disk k) w) ∧
      ∀ s t, traceWedge (fderiv ℝ (flow.Z h s ∘ b) z) (fderiv ℝ (flow.Z h t ∘ b) z) =
        traceWedge (deformation J₄ φ₄ (c₄ s) (c₄ u, z))
          (deformation J₄ φ₄ (c₄ t) (c₄ u, z)) := by
  obtain ⟨a, ha, he, hs⟩ := sphere_affine_chart hx S k hz ho
  obtain ⟨hn, b, hb, hd, hk, hp⟩ := leaf_inverse flow S k hz ho ha he
  obtain ⟨r, hr⟩ := flow.branches h hd
  let p₀ := (c₄ u, z)
  let q₀ := Many.leafMove a p₀
  have eq : q₀ = (c₄ u, flow.affineDisk (b z)) := Prod.ext rfl hk.self_of_nhds.symm
  have ht : Tendsto (Many.leafMove a) (𝓝 p₀) (𝓝 q₀) :=
    (show AnalyticAt ℂ (Many.leafMove a) p₀ from analyticAt_fst.prod ha).continuousAt.tendsto
  have hg : ∀ᶠ p in 𝓝 q₀, RegularMap (flow.branch r) p := by
    rw [eq]
    exact hr.self_of_nhds.2.2.mono fun _ hv => hv.1
  have hf : φ₄ =ᶠ[𝓝 p₀] poincareLog (flow.branch r ∘ Many.leafMove a) := by
    have ht' : Tendsto (Many.leafMove a) (𝓝 p₀) (𝓝 (c₄ u, flow.affineDisk (b z))) := eq ▸ ht
    filter_upwards [Many.leafMove_near ha hn, ht.eventually hg, hs,
      ht'.eventually (flow.branch_reads U₄ hr.self_of_nhds)] with p hv hq h₁ h₂
    obtain ⟨hD, h₁⟩ := h₁
    obtain ⟨_, h₂⟩ := h₂
    have hδ : AnalyticAt ℂ (fibreMap a p) p.2 := hv.1.comp (analyticAt_const.prod analyticAt_id)
    rw [(Many.leafMove_regular (g := flow.branch r) hv.1 hv.2 hq).2]
    exact h₁.unique (read_reparam h₂ hδ hv.2 EventuallyEq.rfl)
  have hu (v) : flow.Z h v ∘ b =ᶠ[𝓝 z]
      markedCurrent J₄ (flow.branch r) (c₄ u) (c₄ v) ∘ fibreMap a p₀ := by
    filter_upwards [hb.continuousAt.eventually (flow.Z_near h v hd hr), hk] with t hv hw
    exact hv.trans (congrArg (markedCurrent J₄ (flow.branch r) (c₄ u) (c₄ v)) hw)
  refine ⟨b, hb, hd, hp, fun s t => ?_⟩
  rw [(hu s).fderiv_eq, (hu t).fderiv_eq]
  exact marked_affine_trace ha hn hg hf (c₄ s) (c₄ t)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
