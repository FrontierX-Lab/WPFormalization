import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageZeros

/-! The contraction divided by the marking equation is an analytic unit locally. -/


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


variable (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    (ht : (F.fixed i hz (𝟙 _)).point =
      (P.curve (F.onIndex i) (F.onChart i z)).prestable.marks t)
    {U : Scheme.{0}} [IsAffine U]
    (r : U ⟶ pullback (F i).chart.span.right (R (F.onIndex i) j).span.left)
    {b : Model e → Point U} (hb : AnalyticPoints b z)
    (hc : ∀ᶠ y in 𝓝 z, b y ≫ r ≫ pullback.fst _ _ = (F i).point y)

open WP.Geometry.SectionConormal
local notation "Pbk" => Scheme.Modules.pullback
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G
local notation "m₀" => (r ≫ B₁) ≫ MarkedChartSpan.left E₁

include hY hZ hb hc in
theorem scalar_ratio [Mono p] (hreg : F.regularPoint i z hz)
    (a : U ⟶ pullback pr p) (ha : r ≫ place F R i j = a ≫ ρ)
    (I : letI := reduced_piece Q i
      (Pbk m₀).obj (conormal (mark hr (Q.family i))) ≅ (Pbk a).obj K₁)
    (E : (Pbk a).obj K₁ ≅ unit U)
    (V : (pullback pr p).affineOpens) (c : Γ(pullback pr p, V.val))
    (hV : (actualStableMarkingDivisorIdeal G).ideal V = Ideal.span {c})
    (l : U ⟶ V.val) (hl : l ≫ V.val.ι = a) :
    let f := fun y => complexPointEval (b y) (LocalRead.scalar (hr := hr) i m₀ a I E)
    let g' := fun y => complexPointEval (b y) (l.appTop (V.val.topIso.inv c))
    ∃ u : Model e → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      (∀ᶠ y in 𝓝 z, f y = g' y * u y) ∧
      ∀ᶠ y in 𝓝 z, ∃ᶠ w in 𝓝 y, g' w ≠ 0 := by
  intro f g'
  have hf : AnalyticAt ℂ f z := hb.self_of_nhds _
  have hg : AnalyticAt ℂ g' z := hb.self_of_nhds _
  have hgf : ∀ᶠ y in 𝓝 z, g' y = 0 ↔ f y = 0 := by
    filter_upwards [hc.eventually_nhds, F.regular_near i hz hreg] with y he hy
    obtain ⟨hy, hh⟩ := hy
    exact (denominator_zero F R i j p hy r he a ha V c hV l hl).trans
      (numerator_zero F R i j p hy r he hh a I E).symm
  have hn : g' z = 0 → fderiv ℂ g' z ≠ 0 ∧ fderiv ℂ f z ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := (denominator_zero F R i j p hz r hc a ha V c hV l hl).mp h
    exact ⟨denominator F R i j p hY hZ hz t ht r hb hc a ha V c hV l hl h,
      numerator F R i j p hY hZ hz t ht r hb hc a I E (hgf.self_of_nhds.mp h)⟩
  obtain ⟨h₁, h₂, h₃⟩ := Division.analytic_value hf hg hgf hn
  refine ⟨_, h₁, h₂, h₃, ?_⟩
  by_cases h : g' z = 0
  · filter_upwards [hg.fderiv.continuousAt.eventually_ne (hn h).1] with y hy
    intro he
    have ht : g' =ᶠ[𝓝 y] (fun _ => 0) := he.mono fun _ hw => not_not.mp hw
    exact hy ((ht.fderiv_eq (𝕜 := ℂ)).trans (fderiv_const_apply _))
  filter_upwards [hg.continuousAt.eventually_ne h] with y hy
  exact fun h' => h'.self_of_nhds hy

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
