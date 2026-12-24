import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularForced
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageReading

/-! Canonical logarithmic readings on smooth fibres of an arbitrary chart. -/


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
    (i : Index Z) (j : Index Y)

local notation "J" => F.onIndex i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

open Deligne.MarkTest

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

open Vertical Position
local notation "E₁" => ComparisonChart.span (Landing.chart (F i))
local notation "E₂" => Pair.span A
local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p


open Deligne.Adjunction Deligne.Split.Vanishing
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

variable (γ : Point (pullback (F i).chart.span.right (R (F.onIndex i) j).span.left))
    (q : Point (pullback (P.family j).family.prestable.projection p))

local notation "z₀" => q ≫ σ
local notation "H" => cartesianStableFamily G z₀

def LogValue [Smooth (H).prestable.projection] (y : Model e) (t : Fin (𝒜).size) (w : ℂ) :
    Prop :=
  ∃ (hy : y ∈ (Q i).coordinates.domain)
    (u : P.curve J (F.onChart i y) ⟶ H),
    ByRoute F R i j p γ y z₀ u ∧
    q = (F.fixed i hy u).point ≫ pullback.fst σ z₀ ∧
    logFibre G z₀ (F.fixed i hy u) ((Q i).frames 0) t w

theorem LogValue.unique [Smooth (H).prestable.projection] {y : Model e} {t : Fin (𝒜).size}
    (hi : inFrame G q t) {w w' : ℂ}
    (h : LogValue F R i j p γ q y t w) (h' : LogValue F R i j p γ q y t w') :
    w = w' := by
  obtain ⟨hy, u, hu, ht, hv⟩ := h
  obtain ⟨_, u', hu', _, hv'⟩ := h'
  obtain rfl := ByRoute.unique F R i j p γ _ _ hu hu'
  rw [ht] at hi
  exact logFibre.unique _ _ _ _ hi hv hv'

theorem LogValue.change [Smooth (H).prestable.projection] {y : Model e} {t t' : Fin (𝒜).size}
    (hi : inFrame G q t) (hj : inFrame G q t') {w : ℂ}
    (h : LogValue F R i j p γ q y t w) :
    LogValue F R i j p γ q y t' (turn G t t' q * w) := by
  obtain ⟨hy, u, hu, ht, hv⟩ := h
  refine ⟨hy, u, hu, ht, ?_⟩
  have H' := logFibre.turn_value _ _ _ _ hv (ht ▸ hi) (ht ▸ hj)
  exact (congrArg (fun a => logFibre G z₀ (F.fixed i hy u)
    ((Q i).frames 0) t' (turn G t t' a * w)) ht).mpr H'

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
