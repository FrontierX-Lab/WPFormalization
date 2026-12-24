import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRouteJet
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageJets

/-! Transport of a vertical test along the landing and the comparison. -/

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

open Jet (base red)

set_option maxHeartbeats 960000 in
-- Follow both comparison morphisms at a single first-order point.
theorem route_vertical (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hreg : F.regularPoint i y hy)
    {γ : Model e → Point (pullback L M)}
    (hγ : letI := (A).affine
          letI := (P J).affine
          AnalyticPoints γ y)
    (hp : ∀ᶠ z in 𝓝 y, γ z ≫ B = (F i).point z) :
    letI := (A).affine
    letI := (P J).affine
    ∃ v, Jet.point hγ v ≫ V ≫ N = base ≫ γ y ≫ V ≫ N ∧
      Jet.point hγ v ≫ place F R i j ≠ base ≫ γ y ≫ place F R i j := by
  let _ := (A).affine
  let _ := (P J).affine
  let _ : Etale M := (A).left
  obtain ⟨w,hw,he,hn⟩ := F.regular_position hr hY hZ i hy
    (C := P.curve J (F.onChart i y)) (𝟙 _) hreg
  obtain ⟨v,rfl⟩ := F.landing_jet hr i hy w hw he
  have h := Jet.point_comp hγ ((F i).regular y hy) B hp v
  have hm : (Jet.point hγ v ≫ V) ≫ M = base ≫ (P J).coordinates.point (F.onChart i y) := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, h]
    exact he
  have hc := Jet.constant M hm
  rw [← Category.assoc red,Jet.point_red] at hc
  refine ⟨v,by simpa only [Category.assoc] using congrArg (· ≫ N) hc,?_⟩
  intro h'
  have ha : Jet.point hγ v ≫ relay F R i j = base ≫ γ y ≫ relay F R i j := by
    apply (A).span.rightCart.hom_ext
    · simp only [Category.assoc]
      exact h'
    simp only [Category.assoc, relay_base]
    exact hc
  apply hn
  rw [← h, ← hp.self_of_nhds]
  simpa only [Category.assoc, relay_left] using congrArg (· ≫ (A).span.toLeft) ha

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
