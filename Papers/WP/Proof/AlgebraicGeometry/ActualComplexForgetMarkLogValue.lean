import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkReadRoute
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshForced

/-! The logarithmic coefficient in a point of the original patch is unambiguous. -/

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

def LogValue (y : Model e) (i : Fin (𝒜).size) (w : ℂ) : Prop :=
  let z := (t) y ≫ σ
  ∃ (hy : y ∈ (Q D.i).coordinates.domain)
    (u : P.curve J (F.onChart D.i y) ⟶ cartesianStableFamily G z),
    D.ByRoute R hx p y z u ∧
    (t) y = (F.fixed D.i hy u).point ≫ pullback.fst σ z ∧
    logNumber G z (F.fixed D.i hy u) ((Q D.i).frames 0) i w

theorem LogValue.unique {y : Model e} {i : Fin (𝒜).size}
    (hi : inFrame G ((t) y) i) {w w' : ℂ}
    (h : D.LogValue R hx p s hs y i w) (h' : D.LogValue R hx p s hs y i w') :
    w = w' := by
  obtain ⟨hy,u,hu,ht,hv⟩ := h
  obtain ⟨_,u',hu',_,hv'⟩ := h'
  obtain rfl := ByRoute.unique D R hx p _ _ hu hu'
  rw [ht] at hi
  exact logNumber.unique _ _ _ _ hi hv hv'

theorem LogValue.change {y : Model e} {i j' : Fin (𝒜).size}
    (hi : inFrame G ((t) y) i) (hj : inFrame G ((t) y) j') {w : ℂ}
    (h : D.LogValue R hx p s hs y i w) :
    D.LogValue R hx p s hs y j' (turn G i j' ((t) y) * w) := by
  obtain ⟨hy,u,hu,ht,hv⟩ := h
  refine ⟨hy,u,hu,ht,?_⟩
  have H := logNumber.turn_value _ _ _ _ hv (ht ▸ hi) (ht ▸ hj)
  exact (congrArg (fun a => logNumber G ((t) y ≫ σ) (F.fixed D.i hy u)
    ((Q D.i).frames 0) j' (turn G i j' a * w)) ht).mpr H

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
