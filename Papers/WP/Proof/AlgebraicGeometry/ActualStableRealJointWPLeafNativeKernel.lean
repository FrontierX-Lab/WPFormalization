import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafNativeSectionDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafNativeShift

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

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre Physical.Liouville
  Moving.FibreIntegral Metric

local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)
local notation "Q₁" => domains hr₁

variable {hr} (N : InteriorSource hr) (U : UniformizesCurves hr)
    {i : Index (families hr)} {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains hr) i x
local notation "Y'" => Pieces.curve (domains hr) i y
local notation "B" => Model d₀ × ℂ
local notation "coords" => FramedChart.coordinates (domains hr i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "Z" => (ver (Model d₀) 1, ver (Model d₀) Complex.I)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₀ hx D₀ (atlas hr) (atlas hr₁)
local notation "H" => Patch.familyPoint (D) R₀ hx D₀ (atlas hr) (atlas hr₁)

open Puncture
local notation "o" => (x, (0 : ℂ))

theorem native_kernel
    (hN : ∀ b t, t ∈ valid hr₁ b → N.normSq b t = hyperbolicSquare hr U b t)
    (μ : SourceMetric hr)
    (t : Fin n) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ (σ : Model d₀ → ℂ) (R : ℝ), AnalyticAt ℂ σ x ∧ σ x = 0 ∧
      (∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) ∧
      (∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ χ : B → ℝ,
        (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ χ p) →
        let F := fun p : B => χ p * sliceKernel μ N (D).i (L) (p.1, σ p.1 + p.2)
        (∀ y ∈ ball x r, IntegrableOn (fun z => F (y, z)) (closedBall (0 : ℂ) r)) ∧
        ContDiffOn ℝ ∞ (fun y => ∫ z in closedBall (0 : ℂ) r, F (y, z)) (ball x r) := by
  obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t hm
  obtain ⟨ρ, f, hρ, hu, hc, hf, hv⟩ := native_section_disk N U hx S k hN μ t σ ha hz he ho
  obtain ⟨T, hT, h⟩ := integral_radius hρ hu hc hf hv
  have hw := native_sheet_smooth hx S k μ σ ha hz
  have hk := native_shifted_kernel N U hx S k μ σ hN ha hz ho
  obtain ⟨R, hR, h'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hw.and hk)
  refine ⟨σ, min T R, ha, hz, he, ho, lt_min hT hR, ?_⟩
  intro r hr hr' χ hχ
  let φ := fun p : B => (p.1, σ p.1 + p.2)
  let W := fun p : B => readMetric μ (D).i (L) (φ p) (ver _ 1) (ver _ Complex.I)
  let G := fun p : B => χ p * (centredRatio N hx S k σ μ p *
    (W p + Real.exp (centredLog N hx S k σ p) / π))
  let F := fun p : B => χ p * sliceKernel μ N (D).i (L) (φ p)
  have hsmall := hr'.trans (min_le_left _ _)
  have hr₂ := hr'.trans (min_le_right _ _)
  obtain ⟨_, hs, hi⟩ := h r hr hsmall W χ
    (fun _ hp => (h' (closedBall_subset_closedBall hr₂ hp)).1) hχ
  have heq (y : Model d₀) (hy : y ∈ ball x r) :
      (fun z => F (y, z)) =ᵐ[volume.restrict (closedBall (0 : ℂ) r)] (fun z => G (y, z)) := by
    filter_upwards [disk_ae r] with z hz'
    have hq : (y, z) ∈ closedBall (o) R := by
      rw [mem_closedBall, Prod.dist_eq]
      exact (max_le (mem_ball.mp hy).le (mem_closedBall.mp hz'.1)).trans hr₂
    exact congrArg (χ (y, z) * ·) ((h' hq).2 hz'.2)
  exact ⟨fun y hy => ((hi []).2 y hy).1.congr (heq y hy).symm,
    hs.congr fun y hy => integral_congr_ae (heq y hy)⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
