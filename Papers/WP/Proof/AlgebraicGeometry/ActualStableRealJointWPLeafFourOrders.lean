import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspCommonRadius
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourFamily

/-! All orders of parameter variation on the same four-point cusp neighborhood. -/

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
variable {i : Index (families h₄)} {x y : Model d₄}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

open Puncture
local notation "K" => prodJ (Hermitian.J d₄)
local notation "Z" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "o" => (x, (0 : ℂ))

theorem fourth_all_orders (μ : SourceMetric h₄)
    (t : Fin 4) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ (σ : Model d₄ → ℂ) (r : ℝ) (f : B → ℝ), AnalyticAt ℂ σ x ∧ σ x = 0 ∧ 0 < r ∧
      let u := centredLog fourMetric hx S k σ
      Regular x r r u ∧ (∀ y ∈ ball x r, CompleteDisk r (fun w => u (y, w))) ∧
      Varies x r r u ∧ (∀ n b, Jet x r r n (baseDir b u)) ∧
      (∀ b bs, Limited x r r (iteratedBase (b :: bs) u) ∧
        Varies x r r (iteratedBase (b :: bs) u)) ∧
      (∀ bs, Limited x r r (iteratedBase bs f)) ∧
      ∀ p ∈ closedBall (o) r, ∀ᶠ q in 𝓝 p,
        ContDiffAt ℝ ∞ f q ∧ (q.2 ≠ 0 →
          centredRatio fourMetric hx S k σ μ q = -u q - 2 * Real.log ‖q.2‖ + f q ∧
          ContDiffAt ℝ ∞ u q ∧ Equation Z (asComplex u) q ∧
          ∀ v w : B, hessian K (fun l => leafWeight fourMetric hx S k (l.1, σ l.1 + l.2)) v w q =
            -hessian K u v w q) := by
  obtain ⟨σ, ha, hz, hc, ⟨f, hf⟩, he⟩ := fourth_family_ratio hx S k μ t hm
  let u := centredLog fourMetric hx S k σ
  obtain ⟨R, hR, hu, hd⟩ := cusp_radii (u := u) hc
    (he.mono fun _ h hn => ⟨(h hn).1, (h hn).2.1⟩)
  obtain ⟨T, hT, ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.and he).eventually_nhds
  let r := min R T
  have hr : 0 < r := lt_min hR hT
  obtain ⟨hu', hd'⟩ := closed_radii (min_le_left R T) hu hd
  refine ⟨σ, r, f, ha, hz, hr, hu', hd', family_varies hr hu' hd',
    all_base_jets hr hu' hd', all_base_directions hr hu' hd', ?_, ?_⟩
  · exact limited_smooth fun _ hp =>
      (ht (closedBall_subset_closedBall (min_le_right _ _) hp)).self_of_nhds.1.1
  intro p hp
  filter_upwards [ht (closedBall_subset_closedBall (min_le_right _ _) hp)] with q hq
  exact ⟨hq.1.1, fun hn => ⟨hq.1.2 hn, hq.2 hn⟩⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
