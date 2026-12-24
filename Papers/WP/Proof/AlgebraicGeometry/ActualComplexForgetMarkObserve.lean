import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkIsometry
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshLogTransport

/-! The squared norm depends only on the ambient point and the logarithmic frame. -/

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

def Observed (y : Model e) (q : k ⟶ (𝒳)) (i : Fin (𝒜).size) (w : ℂ) : Prop :=
  let z := q ≫ σ
  ∃ (hy : y ∈ (Q D.i).coordinates.domain)
    (u : P.curve J (F.onChart D.i y) ⟶ cartesianStableFamily G z),
    q = (F.fixed D.i hy u).point ≫ pullback.fst σ z ∧
    logNumber G z (F.fixed D.i hy u) ((Q D.i).frames 0) i w

theorem LogValue.observed {y : Model e} {i : Fin (𝒜).size} {w : ℂ}
    (h : D.LogValue R hx p s hs y i w) : D.Observed p y ((t) y) i w := by
  obtain ⟨hy,u,_,hq,hf⟩ := h
  exact ⟨hy,u,hq,hf⟩

variable [∀ a, LocallyOfFiniteType (Z a).ground] {V : Q.Pairs}
    (m : Hermitian.Metric (line V 0))

set_option maxHeartbeats 550000 in
-- Identify the two marked lifts over the same central fibre and compare their line frames.
theorem Observed.metric (E : Patch F (P.curve j x))
    {q : k ⟶ (𝒳)} {i : Fin (𝒜).size} (hi : inFrame G q i)
    {y y' : Model e} {w w' : ℂ}
    (h : D.Observed p y q i w) (h' : E.Observed p y' q i w') :
    m.normSq D.i y * Complex.normSq w = m.normSq E.i y' * Complex.normSq w' := by
  obtain ⟨hy,u,hq,hv⟩ := h
  obtain ⟨hy',u',hq',hv'⟩ := h'
  let W₁ := F.fixed D.i hy u
  let W₁' := F.fixed E.i hy' u'
  have he : W₁.point = W₁'.point := by
    apply pullback.hom_ext
    · exact hq.symm.trans hq'
    exact W₁.section_eq.trans W₁'.section_eq.symm
  obtain ⟨a,ha⟩ := logNumber.transport G (q ≫ σ) W₁ ((Q D.i).frames 0)
    W₁' ((Q E.i).frames 0) (hq ▸ hi) he hv hv'
  exact metric_iso m hy hy' a ha

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
