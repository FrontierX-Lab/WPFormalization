import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourHessian

/-! Curvature at the moving mark in coordinates centred at the old section. -/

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
variable {qₙ : ℕ}
local notation "h₄" => (Surface.Sphere.Universal.stable_count qₙ)
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedSphereMetric h₄)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 ((qₙ + 3) + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (Surface.Sphere.Universal.stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (Surface.Sphere.Universal.stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (Surface.Sphere.Universal.stable_count qₙ)) ((domains
      (Surface.Sphere.Universal.stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)
local notation "centre" => (x, (0 : ℂ))

theorem fourth_centred (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (ho : ∀ᶠ p in 𝓝 (centre), p.2 ≠ σ p.1 → offSection hx S k p) :
    ∀ᶠ p in 𝓝 (centre), p.2 ≠ 0 → ∀ u v : B,
      hessian K (fun q => leafWeight N₄ hx S k (q.1, σ q.1 + q.2)) u v p =
      -hessian K (centredLog N₄ hx S k σ) u v p := by
  let F := fun p : B => (p.1, σ p.1 + p.2)
  have hf : AnalyticAt ℂ F (centre) := analyticAt_fst.prod ((ha.comp analyticAt_fst).add
    analyticAt_snd)
  have ht : Tendsto F (𝓝 (centre)) (𝓝 (centre)) := by
    have he := hf.continuousAt.tendsto
    rwa [show F (centre) = (centre) from Prod.ext rfl (by change σ x + 0 = 0; rw [hz, add_zero])]
      at he
  have h₀ : (0 : ℂ) ∈ ball 0 (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  have hr' := ht.eventually (sphere_ratio hx S k h₀)
  have hw := ht.eventually ((leaf_regular N₄ U₄ hx S k (fun _ _ _ => rfl)
    h₀).eventually_nhds)
  have hh := (continuous_fst.tendsto (centre)).eventually ha.eventually_analyticAt
  have hc := centred_metric N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl)
  filter_upwards [ht.eventually ho.eventually_nhds, hf.eventually_analyticAt, hh, hr', hw,
    hc.eventually_nhds] with p hp hs ht' hrp hwp hcp hn
  have hu : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
    (continuous_snd.tendsto p).eventually (isOpen_compl_singleton.eventually_mem
      (show p.2 ∈ ({0} : Set ℂ)ᶜ from hn))
  have hn' : (F p).2 ≠ σ (F p).1 := fun h => hn (add_left_cancel (h.trans (add_zero _).symm))
  have hi : ∀ᶠ q in 𝓝 (F p), q.2 ≠ σ q.1 :=
    by
      have hq : ContinuousAt (fun q : B => q.2 - σ q.1) (F p) :=
        continuous_snd.continuousAt.sub ((show ContinuousAt σ (F p).1 from ht'.continuousAt).comp
          (continuous_fst.continuousAt (x := F p)))
      filter_upwards [hq.eventually_ne (sub_ne_zero.mpr hn')] with q ht''
      exact sub_ne_zero.mp ht''
  have ho' := hi.mp hp
  obtain ⟨c, h₁, h₂, he⟩ := hrp ho'
  refine total_logarithmic ((hu.mp hcp).mono fun _ h => h.1) ?_ (h₁.comp hs) h₂ ?_
  · filter_upwards [hs.eventually_analyticAt, hs.continuousAt.eventually (ho'.mp hwp)]
      with q hq hq'
    exact hq'.1.comp q (hq.contDiffAt.restrict_scalars ℝ)
  filter_upwards [hu, hs.continuousAt.eventually he] with q hq hq'
  rw [centredLog, ite_eq_right hq]
  exact hq'

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
