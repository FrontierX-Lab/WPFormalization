import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkOffValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkDense

/-! The actual scalar quotient agrees with the intrinsic value off the marked sections. -/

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

variable [IsOpenImmersion p]
local notation "away" => Patch.awaySet D R hx p s hs

open scoped Classical in
def logarithmic (i : Fin (𝒜).size) (y : Model e) : ℂ :=
  if h : ∃ w, D.LogValue R hx p s hs y i w then h.choose else 0

omit [IsOpenImmersion p] in
theorem LogValue.read {y : Model e} {i : Fin (𝒜).size} (hi : inFrame G ((t) y) i)
    {w : ℂ} (h : D.LogValue R hx p s hs y i w) : w = D.logarithmic R hx p s hs i y := by
  have he : ∃ a, D.LogValue R hx p s hs y i a := ⟨w,h⟩
  rw [logarithmic,dite_eq_left he]
  exact h.unique D R hx p s hs hi he.choose_spec

theorem chartedAt.facts {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {i : Fin (𝒜).size} (hi : inFrame G ((t) (D.a z)) i) {u : Model e → ℂ}
    (h : D.chartedAt R hx p s hs i z u) :
    ∀ᶠ y in 𝓝 (D.a z), y ∈ away →
      D.LogValue R hx p s hs y i (D.logarithmic R hx p s hs i y) ∧
      u y = D.logarithmic R hx p s hs i y ∧
      ∀ l, inFrame G ((t) y) l → D.logarithmic R hx p s hs l y =
        turn G i l ((t) y) * D.logarithmic R hx p s hs i y := by
  filter_upwards [h.off D R hx p s hs hz,D.lifted_open R hx p s hs hz hi] with y hy hy'
  intro ho
  have hv := hy ho
  have he := hv.read D R hx p s hs hy'
  refine ⟨he ▸ hv,he,?_⟩
  intro l hl
  rw [← he]
  exact ((hv.change D R hx p s hs hy' hl).read D R hx p s hs hl).symm

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
