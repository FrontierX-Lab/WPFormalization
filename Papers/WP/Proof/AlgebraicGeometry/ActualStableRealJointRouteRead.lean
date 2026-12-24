import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassagePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionChainRule
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAnalyticCoordinate

/-! Changing base coordinates at a comparison point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y) {x : Model d}

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "N" => MarkedChartSpan.right (Pair.span A)
local notation "G" => StableMarkedFamilyOver.family (P.family j)

local notation "o" => IsLocalRing.closedPoint ℂ

local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

theorem route_base (hx : x ∈ (P j).coordinates.domain)
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    {w : Point (pullback L M)} (hc : w ≫ V ≫ N = (P j).coordinates.point x)
    (γ : Model e → Point (pullback L M))
    (hγ : letI := (A).affine
          letI := (P J).affine
          PointLift B (F i).point y w γ) :
    ∃ b : Model e → Model d, AnalyticAt ℂ b y ∧ b y = x ∧
      ∀ᶠ z in 𝓝 y, b z ∈ (P j).coordinates.domain ∧
        γ z ≫ V ≫ N = (P j).coordinates.point (b z) := by
  let _ := (A).affine
  let _ := (P J).affine
  let _ := (P j).affine
  let t := fun z => γ z ≫ V ≫ N
  have ht : AnalyticPoints t y := hγ.analytic.comp _
  have he : t y = (P j).coordinates.point x := by
    dsimp only [t]
    rw [hγ.at_center,hc]
  have hg : ∀ᶠ z in 𝓝 y, t z ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [hγ.projects, (Q i).coordinates.isOpen.eventually_mem hy] with z hz ht'
    dsimp only [t]
    rw [Category.assoc, Category.assoc, ← (A).span.comm, ← Category.assoc V,
      ← pullback.condition, Category.assoc, ← Category.assoc, hz, ← Category.assoc,
      (F i).right _ ht']
    exact (P J).coordinates.ground_eq (F.mapsChart i ht')
  exact ⟨(P j).coordinates.read ∘ t,(P j).coordinates.read_analytic ht,
    by rw [Function.comp_apply,he,(P j).coordinates.read_point hx],
    (P j).coordinates.recovers ht hg hx he⟩

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
