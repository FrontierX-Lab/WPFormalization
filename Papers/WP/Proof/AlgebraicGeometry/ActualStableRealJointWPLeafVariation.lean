import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspPolydisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreMetric

/-! Uniform control up to the marked point for the genuine hyperbolic source. -/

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

theorem marked_variation (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (t : Fin n) (hm : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ (σ : Model d₀ → ℂ) (r : ℝ), AnalyticAt ℂ σ x ∧ σ x = 0 ∧ 0 < r ∧
      let u := centredLog N hx S k σ
      Regular x r r u ∧ (∀ y ∈ ball x r, CompleteDisk r (fun z => u (y, z))) ∧
        Varies x r r u ∧ ∀ b, Limited x r r (baseDir b u) := by
  obtain ⟨σ, ha, hz, hc, he⟩ := centred_family N U hx S k hN t hm
  obtain ⟨r, hr, hu, hd⟩ := cusp_radii (u := centredLog N hx S k σ) hc he
  exact ⟨σ, r, ha, hz, hr, hu, hd, family_varies hr hu hd, first_variation hr hu hd⟩

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)

theorem four_variation {j : Index (families h₄)} {p : Model (WP.dimension 0 4)}
    (hp : p ∈ (domains h₄ j).coordinates.domain)
    [Smooth ((domains h₄).curve j p).prestable.projection]
    (T : Forget.Fibre.System (forget h₄) ((domains h₄).curve j p))
    (l : Fin T.size) (t : Fin 4)
    (hm : (T.disk l).point 0 = ((domains h₄).curve j p).prestable.marks t) :
    ∃ (σ : Model (WP.dimension 0 4) → ℂ) (r : ℝ), AnalyticAt ℂ σ p ∧ σ p = 0 ∧ 0 < r ∧
      Varies p r r (centredLog fourMetric hp T l σ) ∧
      ∀ b, Limited p r r (baseDir b (centredLog fourMetric hp T l σ)) := by
  obtain ⟨σ, r, ha, hz, hr, _, _, he, hd⟩ :=
    marked_variation fourMetric (genusZero_uniformizes h₄) hp T l (fun _ _ _ => rfl) t hm
  exact ⟨σ, r, ha, hz, hr, he, hd⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
