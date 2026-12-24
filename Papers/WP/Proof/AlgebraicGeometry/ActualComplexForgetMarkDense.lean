import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkOpenReading

/-! Density of the off-mark locus and canonical extension by its limits. -/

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


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Adjunction

local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁

variable {N : Type} [CommRing N]


open WP.Geometry.ModuleHomSheaf.UnitPullback
local notation "Pbk" => Scheme.Modules.pullback
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

variable [IsOpenImmersion p]


open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G

def awaySet : Set (Model e) :=
  {v | ¬ ∃ i, (t) v = ((t) v ≫ (G).prestable.projection) ≫ (G).prestable.marks i}

local notation "𝒟" => awaySet D R hx p s hs

def extendAway (f : Model e → ℂ) (v : Model e) := limUnder (𝓝[𝒟] v) f

omit [IsOpenImmersion p] in
theorem extend_away {v : Model e} {f b : Model e → ℂ}
    (hd : ∀ᶠ w in 𝓝 v, (𝓝[𝒟] w).NeBot) (hb : AnalyticAt ℂ b v)
    (h : ∀ᶠ w in 𝓝 v, w ∈ 𝒟 → b w = f w) :
    D.extendAway R hx p s hs f =ᶠ[𝓝 v] b := by
  filter_upwards [hd, hb.eventually_analyticAt, eventually_eventually_nhds.mpr h] with w hw hc he
  have h₁ : b =ᶠ[𝓝[𝒟] w] f := eventually_nhdsWithin_iff.mpr he
  exact (hc.continuousAt.continuousWithinAt.tendsto.congr' h₁).limUnder_eq

variable [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]

theorem quotient_dense {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {i : Fin (𝒜).size} {u : Model e → ℂ} (h : D.quotientAt R hx p s hs i z u) :
    ∀ᶠ v in 𝓝 (D.a z), (𝓝[𝒟] v).NeBot := by
  obtain ⟨V,hl,m,hu,hc,_,hd⟩ := h
  have he := D.mark_near R hx p s hs V _ hc hz hu
  filter_upwards [hd, eventually_eventually_nhds.mpr he] with v hv he'
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply mem_closure_iff_frequently.mpr
  exact (hv.and_eventually he').mono fun w hw => fun h' => hw.1 (hw.2.mpr h')

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
