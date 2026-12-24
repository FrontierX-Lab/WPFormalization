import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourSectionDisk

/-! Differentiating the original four-point metric integral through a moving cusp. -/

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


open Physical.Liouville.Puncture
local notation "Z" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "o" => (x, (0 : ℂ))

theorem fourth_integral_full (μ : SourceMetric h₄)
    (t : Fin 4) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ (σ : Model d₄ → ℂ) (R : ℝ), AnalyticAt ℂ σ x ∧ σ x = 0 ∧
      (∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) ∧
      (∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ W χ : B → ℝ,
        (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ W p) →
        (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ χ p) →
        let F := fun p => χ p * (centredRatio fourMetric hx S k σ μ p *
          (W p + Real.exp (centredLog fourMetric hx S k σ p) / π))
        let u := centredLog fourMetric hx S k σ
        let m := logControl (fun z => u (x, z)) * areaControl (fun z => u (x, z))
        IntegrableOn m (closedBall (0 : ℂ) r) ∧ ContDiffOn ℝ ∞ (diskPush r F) (ball x r) ∧
        ∀ bs : List (Model d₄), Estimate x r m (iteratedBase bs F) ∧
          ∀ y ∈ ball x r, IntegrableOn (fun z => iteratedBase bs F (y, z)) (closedBall (0 : ℂ) r) ∧
            iteratedDirection bs (diskPush r F) y = diskPush r (iteratedBase bs F) y := by
  obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t hm
  obtain ⟨T, f, hT, hu, hc, hf, hv⟩ := fourth_section_disk hx S k μ t σ ha hz he ho
  obtain ⟨R, hR, h⟩ := integral_radius hT hu hc hf hv
  exact ⟨σ, R, ha, hz, he, ho, hR, h⟩

theorem fourth_integral (μ : SourceMetric h₄)
    (t : Fin 4) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ (σ : Model d₄ → ℂ) (R : ℝ), AnalyticAt ℂ σ x ∧ σ x = 0 ∧
      (∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) ∧
      (∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ W χ : B → ℝ,
        (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ W p) →
        (∀ p ∈ closedBall (o) r, ContDiffAt ℝ ∞ χ p) →
        let F := fun p => χ p * (centredRatio fourMetric hx S k σ μ p *
          (W p + Real.exp (centredLog fourMetric hx S k σ p) / π))
        (∀ y ∈ ball x r, IntegrableOn (fun z => F (y, z)) (closedBall (0 : ℂ) r)) ∧
        ContDiffOn ℝ ∞ (fun y => ∫ z in closedBall (0 : ℂ) r, F (y, z)) (ball x r) := by
  obtain ⟨σ, R, ha, hz, he, ho, hR, h⟩ := fourth_integral_full hx S k μ t hm
  refine ⟨σ, R, ha, hz, he, ho, hR, ?_⟩
  intro r hr hr' W χ hw hχ
  obtain ⟨_, hh, hi⟩ := h r hr hr' W χ hw hχ
  exact ⟨fun y hy => ((hi []).2 y hy).1, hh⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
