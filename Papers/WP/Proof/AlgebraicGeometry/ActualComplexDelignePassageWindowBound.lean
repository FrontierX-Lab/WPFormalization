import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBound
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowOpen

/-! Both uncut fields are locally bounded above the open complement of the four divisors. -/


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


open Deligne Deligne.Symbol Deligne.Split.Vanishing ArbitraryLogarithmic
variable {k₀ : DetFrames P} {x₀ : Model d} (D : Symbol.Germ B (k₀ j) (P j).coordinates x₀)
    {z : Model e} (γ : Model e → Point
      (pullback (F i).chart.span.right (R (F.onIndex i) j).span.left))
    (q : Model e → Point (pullback (P.family j).family.prestable.projection D.p))
    [∀ a, LocallyOfFiniteType (Z a).ground] {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "G₀" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j))
  (Symbol.Germ.p D)
local notation "ρ₀" => pullback.fst pr (Symbol.Germ.p D)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "A₀" => actualStableLogarithmicFiniteFrames_arbitraryBase G₀

theorem window_bound
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ z)
    (hc : ∀ᶠ y in 𝓝 z, γ y ≫ B₁ = (F i).point y)
    (hq : ∀ᶠ y in 𝓝 z, γ y ≫ place F R i j = q y ≫ ρ₀)
    (hz : z ∈ (Q i).coordinates.domain)
    (t : Fin (A₀).size) (u : Model e → ℂ) (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0)
    (ht : inFrame G₀ (q z) t)
    (hw : (q z ≫ ρ₀) o ∈ System.windowOpen D) :
    let Φ := field (P := P) i j D.p q m t u
    let v := main D.seed.terms
    let w := other D.seed.terms
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ y in 𝓝 z,
      (‖Φ v y‖ < b ∧ InFrame m i (Φ v) y) ∧
      (‖Φ w y‖ < b ∧ InFrame m i (Φ w) y) := by
  let _ := D.open_map
  obtain ⟨a, ha, he⟩ := hw.1
  have h : a = q z o := (ρ₀).isOpenEmbedding.injective he
  subst a
  obtain ⟨⟨⟨ha, hb⟩, hc'⟩, hd⟩ := ha
  obtain ⟨c, h₁, h₂⟩ := field_bound F R i j D.p γ q m t u hγ hc hq hz hu hn ht
    (main D.seed.terms) ha hb
  obtain ⟨d', h₃, h₄⟩ := field_bound F R i j D.p γ q m t u hγ hc hq hz hu hn ht
    (other D.seed.terms) hc' hd
  refine ⟨max c d', lt_max_of_lt_left h₁, ?_⟩
  filter_upwards [h₂, h₄] with y hy hy'
  exact ⟨⟨lt_max_of_lt_left hy.1, hy.2⟩, lt_max_of_lt_right hy'.1, hy'.2⟩

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
