import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafShiftKernel

/-! Smoothness and absolute integrability of the actual shifted slice kernel. -/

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

open Puncture
local notation "o" => (x, (0 : ℂ))

theorem fourth_kernel (μ : SourceMetric h₄)
    (t : Fin 4) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ (σ : Model d₄ → ℂ) (R : ℝ), AnalyticAt ℂ σ x ∧ σ x = 0 ∧
      (∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) ∧
      (∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ χ : B → ℝ,
        (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ χ p) →
        let F := fun p : B => χ p * sliceKernel μ fourMetric (D).i (L) (p.1, σ p.1 + p.2)
        (∀ y ∈ ball x r, IntegrableOn (fun z => F (y, z)) (closedBall (0 : ℂ) r)) ∧
        ContDiffOn ℝ ∞ (fun y => ∫ z in closedBall (0 : ℂ) r, F (y, z)) (ball x r) := by
  obtain ⟨σ, T, ha, hz, he, ho, hT, h⟩ := fourth_integral hx S k μ t hm
  have hw := sheet_read_smooth hx S k μ σ ha hz
  have hk := shifted_kernel_eq hx S k μ σ ha hz ho
  obtain ⟨R, hR, h'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hw.and hk)
  refine ⟨σ, min T R, ha, hz, he, ho, lt_min hT hR, ?_⟩
  intro r hr hr' χ hχ
  let φ := fun p : B => (p.1, σ p.1 + p.2)
  let W := fun p : B => readMetric μ (D).i (L) (φ p) (ver _ 1) (ver _ Complex.I)
  let G := fun p : B => χ p * (centredRatio fourMetric hx S k σ μ p *
    (W p + Real.exp (centredLog fourMetric hx S k σ p) / π))
  let F := fun p : B => χ p * sliceKernel μ fourMetric (D).i (L) (φ p)
  have hsmall := hr'.trans (min_le_left _ _)
  have hr₂ := hr'.trans (min_le_right _ _)
  obtain ⟨hi, hs⟩ := h r hr hsmall W χ
    (fun _ hp => (h' (closedBall_subset_closedBall hr₂ hp)).1) hχ
  have heq (y : Model d₄) (hy : y ∈ ball x r) :
      (fun z => F (y, z)) =ᵐ[volume.restrict (closedBall (0 : ℂ) r)] (fun z => G (y, z)) := by
    filter_upwards [disk_ae r] with z hz'
    have hq : (y, z) ∈ closedBall (o) R := by
      rw [mem_closedBall, Prod.dist_eq]
      exact (max_le (mem_ball.mp hy).le (mem_closedBall.mp hz'.1)).trans hr₂
    exact congrArg (χ (y, z) * ·) ((h' hq).2 hz'.2)
  exact ⟨fun y hy => (hi y hy).congr (heq y hy).symm,
    hs.congr fun y hy => integral_congr_ae (heq y hy)⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
