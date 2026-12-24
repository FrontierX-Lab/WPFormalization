import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageVertical

/-! First jets on an affine landing neighborhood at a collision. -/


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


open Jet (red base)

variable (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    (ht : (F.fixed i hz (𝟙 _)).point =
      (P.curve (F.onIndex i) (F.onChart i z)).prestable.marks t)
    {U : Scheme.{0}} [IsAffine U]
    (r : U ⟶ pullback (F i).chart.span.right (R (F.onIndex i) j).span.left)
    {b : Model e → Point U} (hb : AnalyticPoints b z)
    (hc : ∀ᶠ y in 𝓝 z, b y ≫ r ≫ pullback.fst _ _ = (F i).point y)

set_option maxHeartbeats 960000 in
-- Track the landed jet through both iterated pullbacks.
include hY hZ ht hc in
theorem vertical_at [Mono p] (a : U ⟶ pullback pr p) (ha : r ≫ place F R i j = a ≫ ρ) :
    ∃ v, let u := Jet.point hb v ≫ a
         u ≫ σ = base ≫ red ≫ u ≫ σ ∧ u ≠ base ≫ red ≫ u := by
  obtain ⟨w, hw, he, hn⟩ := F.marked_position hr hY hZ i hz
    (C := P.curve J (F.onChart i z)) (𝟙 _) t ht
  obtain ⟨v, rfl⟩ := F.landing_jet hr i hz w hw he
  have h : (Jet.point hb v ≫ r) ≫ B₁ = Jet.point ((F i).regular z hz) v := by
    rw [Category.assoc]
    exact Jet.point_comp hb ((F i).regular z hz) (r ≫ B₁) hc v
  refine ⟨v, vertical F R i j p (Jet.point hb v ≫ r) (Jet.point hb v ≫ a) ?_
    (w := (P J).coordinates.point (F.onChart i z)) ?_ ?_⟩
  · rw [Category.assoc, ha, Category.assoc]
  · rwa [h]
  rw [h, ← Category.assoc red, hw]
  exact hn

set_option maxHeartbeats 960000 in
-- Track the landed jet through both iterated pullbacks.
include hY hZ ht hc in
theorem fresh_at :
    letI := reduced_piece Q i
    ∃ v, ¬ critical (drop hr (Q.family i))
      (Jet.point hb v ≫ (r ≫ B₁) ≫ (E₁).left) := by
  let _ := reduced_piece Q i
  obtain ⟨w, hw, he, hn⟩ := Jet.marked_fresh hr F hY hZ i hz t
    (C := P.curve J (F.onChart i z)) (𝟙 _) ht
  obtain ⟨v, rfl⟩ := F.landing_jet hr i hz w hw he
  refine ⟨v, ?_⟩
  rwa [← Category.assoc, Jet.point_comp hb ((F i).regular z hz) (r ≫ B₁) hc v]

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
