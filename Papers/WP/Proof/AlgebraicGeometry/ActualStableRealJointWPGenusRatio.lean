import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusSquare

/-! The quotient of the two metrics is the square of a nonzero analytic function. -/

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

local notation "Fr" p:max => Surface.fibreFrame
  (LocalChart.point (FramedChart.coordinates ((Q₅) (Patch.i (D)))) ((L) p))
  (FramedChart.frames ((Q₅) (Patch.i (D))) 0)

theorem marked_ratio (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) :
    ∀ᶠ p in 𝓝 (x, z), (∀ᶠ q in 𝓝 p, offSection hx S k q) →
      ∃ c : B → ℂ, AnalyticAt ℂ c p ∧ c p ≠ 0 ∧
        ∀ᶠ q in 𝓝 p, leafWeight (markedMetric h₄) hx S k q =
          Real.log (Complex.normSq (c q) /
            (2 * Real.exp (leafLog (markedMetric h₄) hx S k q))) := by
  have hr' := S.regular_slices R₄ hx D₄ (atlas h₄) (atlas h₅)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ht := (D).observes_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd
  have hl := ((D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd).1
  have hy := continuous_fst.tendsto (x, z)
  filter_upwards [(hy.eventually hr').eventually_nhds,
    (hy.eventually (Patch.smooth_near hx inferInstance)).eventually_nhds,
    ((continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem hz)).eventually_nhds,
    ht.eventually_nhds, hl.eventually_analyticAt,(covers hx S k hz).eventually_nhds,
    S.family_germ R₄ hx D₄ (atlas h₄) (atlas h₅) k hd]
    with p hp hp' hs ht' hl' hv hg ho
  obtain ⟨a,f,ha,hf,he⟩ := arcs hx S k hv hg hl'
  let s := fun q : B => (q, (0 : ℂ))
  have hst : AnalyticAt ℂ s p := analyticAt_id.prod analyticAt_const
  let c := fun q : B => a q * fderiv ℂ f (s q) (0,1)
  have hc : AnalyticAt ℂ c p :=
    ha.mul (((ContinuousLinearMap.apply ℂ ℂ ((0,1) : B × ℂ)).analyticAt _).comp
      (hf.fderiv.comp (f := s) hst))
  have hh : ∀ᶠ q in 𝓝 p, c q ≠ 0 ∧ (markedMetric h₄).normSq (D).i ((L) q) =
      Complex.normSq ((c q)⁻¹) / (2 * Real.exp (leafLog (markedMetric h₄) hx S k q)) := by
    filter_upwards [hp,hp',hs,ht'.eventually_nhds,hl'.eventually_analyticAt,
      ho.eventually_nhds,he,hst.continuousAt.eventually hf.eventually_analyticAt]
      with q hq hq' hs' htq hlq ho' hqe hqf
    let _ := hq'.2
    have hm : HasDerivAt (fun w : ℂ => (q,w)) (0,1) (0 : ℂ) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have h' := marked_square hx S k hq'.1 hq hs' hlq htq ho'
      (hqe ho'.self_of_nhds)
    have hd' : deriv (fun w => f (q,w)) 0 = fderiv ℂ f (s q) (0,1) :=
      (hqf.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hm).deriv
    rw [hd'] at h'
    exact h'
  have hn := hh.self_of_nhds.1
  exact ⟨fun q => (c q)⁻¹, hc.inv hn,inv_ne_zero hn,
    hh.mono fun _ h => congrArg Real.log h.2⟩

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
