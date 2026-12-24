import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkChosen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageLocalUnit

/-! The regular scalar agrees locally with the original extended frame on smooth patches. -/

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

namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

local notation "C₀" => Pieces.curve P j x
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

open Deligne.MarkTest

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

open Vertical Position
local notation "E₁" => ComparisonChart.span (Landing.chart (F D.i))
local notation "E₂" => Pair.span A
local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p


local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁
open Deligne.Adjunction

open Deligne.Split.Vanishing
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G
variable [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]

local notation "away" => Patch.awaySet D R hx p s hs

theorem passage_value {y : Model e} {i : Fin (𝒜).size} {w : ℂ}
    (h : letI : Smooth (cartesianStableFamily G ((t) y ≫ σ)).prestable.projection :=
        inferInstanceAs (Smooth (pullback.snd (G).prestable.projection ((t) y ≫ σ)))
      Passage.LogValue F R D.i j p (D.route R hx y) ((t) y) y i w) :
    D.LogValue R hx p s hs y i w := h

theorem passage_agrees {y : Model e} {i : Fin (𝒜).size} {u : Model e → ℂ}
    (hu : AnalyticAt ℂ u y)
    (h : Passage.Represents F R D.i j p (D.route R hx) (t) y i u) :
    D.extendAway R hx p s hs (D.logarithmic R hx p s hs i) =ᶠ[𝓝 y] u := by
  refine D.extend_away R hx p s hs ?_ hu ?_
  · filter_upwards [h.2.1] with v hv
    exact mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_frequently.mpr hv)
  · filter_upwards [h.2.2, h.1] with v hv hv'
    intro ho
    exact (D.passage_value R hx p s hs
      (hv ho (inferInstanceAs (Smooth (pullback.snd (G).prestable.projection ((t) v ≫ σ)))))).read
        D R hx p s hs hv'

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
