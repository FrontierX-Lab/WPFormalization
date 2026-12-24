import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkExtend

/-! Propagate a continuous identity from the unmarked locus to a full neighbourhood on a sheet. -/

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

local notation "𝒟" => awaySet D R hx p s hs
local notation "A₀" => extendAway D R hx p s hs

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
local notation "L₀" => sheet D R hx he hY hZ
local notation "N₀" => ambient D R hx

omit [IsOpenImmersion p] in
theorem sheet_identity {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (hd : ∀ᶠ v in 𝓝 (D.a z), (𝓝[𝒟] v).NeBot)
    (a b : Model d × ℂ → ℝ)
    (h : ∀ᶠ w in 𝓝 (x, z), ContinuousAt a w ∧ ContinuousAt b w ∧
      ((L₀) w ∈ 𝒟 → a w = b w)) :
    a =ᶠ[𝓝 (x, z)] b := by
  have ht := (D.ambient_analytic R hx hz).continuousAt.tendsto
  rw [D.ambient_at R hx hz] at ht
  have h₀ := D.sheet_ambient R hx he hY hZ hz
  have hh : a ∘ (N₀) =ᶠ[𝓝 (D.a z)] b ∘ (N₀) := by
    have hp := ht.eventually h
    filter_upwards [hd,hp,(D.ambient_analytic R hx hz).eventually_analyticAt,
      eventually_eventually_nhds.mpr (hp.and h₀)] with v hv hw ha hq
    have h₁ : ContinuousAt (a ∘ (N₀)) v := hw.1.comp ha.continuousAt
    have h₂ : ContinuousAt (b ∘ (N₀)) v := hw.2.1.comp ha.continuousAt
    have h₃ : a ∘ (N₀) =ᶠ[𝓝[𝒟] v] b ∘ (N₀) := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [hq] with w h'
      intro hm
      apply h'.1.2.2
      rw [show (L₀) ((N₀) w) = w from h'.2]
      exact hm
    exact tendsto_nhds_unique ((h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' h₃)
      (h₂.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨ha,hb⟩ := D.sheet_near R hx he hY hZ hz
  have hu := ha.continuousAt.tendsto
  rw [D.sheet_at R hx he hY hZ hz] at hu
  filter_upwards [hu.eventually hh,hb] with w hw h'
  have h₁ : (N₀) ((L₀) w) = w := Prod.ext h'.2.2.1 h'.2.2.2
  simpa only [Function.comp_apply,h₁] using hw

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
