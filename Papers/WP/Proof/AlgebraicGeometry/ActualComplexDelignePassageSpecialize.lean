import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkSpecializeRoute
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageArrow

/-! Passage from a comparison chart to the two fixed fibre lifts. -/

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

variable (γ : k ⟶ pullback (F i).chart.span.right (R (F.onIndex i) j).span.left)

local notation "Q₁" => Pieces.family Q i
local notation "L₁" => MarkedChartSpan.left E₁
open Deligne.Adjunction

variable {N : Type} [CommRing N] {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (r : pt N ⟶ pullback (F i).chart.span.right (R (F.onIndex i) j).span.left)
    (a : pt N ⟶ pullback (P.family j).family.prestable.projection p)
    (b : k ⟶ pt N)
    (z : k ⟶ pt B)
local notation "H" => cartesianStableFamily G z
local notation "d₁" => pullback.fst σ z
local notation "q₁" => pullback.snd σ z
local notation "π" => pullback.snd σ (a ≫ σ)
local notation "δ" => pullback.fst σ (a ≫ σ)
local notation "w" => graphPoint G a
local notation "m₀" => (r ≫ B₁) ≫ L₁

set_option maxHeartbeats 1250000 in
-- Identify the two fixed-fibre lifts using the full Cartesian square on the graph.
theorem specialize_route (ha : r ≫ place F R i j = a ≫ ρ)
    (hr' : b ≫ r = γ)
    (hc : b ≫ r ≫ B₁ = (F i).point y)
    (hz : b ≫ a ≫ σ = z)
    (f : letI := reduced_piece Q i
      pullback σ (a ≫ σ) ⟶ (removed hr Q₁).family.prestable.curve)
    (h : Follows F R i j p r π δ f)
    (hf : letI := reduced_piece Q i
      IsPullback f π (removed hr Q₁).family.prestable.projection m₀)
    (he : letI := reduced_piece Q i
      w ≫ f = m₀ ≫ mark hr Q₁) :
    ∃ (u : P.curve J (F.onChart i y) ⟶ H)
      (l : (H).prestable.curve ⟶ pullback σ (a ≫ σ)),
      let W := F.fixed i hy u
      ByRoute F R i j p γ y z u ∧ l ≫ δ = d₁ ∧ l ≫ π = q₁ ≫ b ∧ W.previous = l ≫ f ∧
      W.point ≫ l = b ≫ w ∧ b ≫ a = W.point ≫ d₁ := by
  let _ := reduced_piece Q i
  have ht : z ≫ p = (b ≫ r ≫ V₁) ≫ (E₂).right := by
    rw [← hz, Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc a, ← ha]
    simp only [Category.assoc, place_base]
  obtain ⟨l, hl, hp, _⟩ := diagonal_pull G a z b hz
  change l ≫ δ = d₁ at hl
  change l ≫ π = q₁ ≫ b at hp
  have hs : w ≫ π = 𝟙 _ := graph_snd G a
  have hd : w ≫ δ = a := graph_fst G a
  obtain ⟨u, hu', hu⟩ := Follows.by_route F R i j p γ hy z h b hr' hc ht l hl hp
  let W := F.fixed i hy u
  have hm : b ≫ m₀ = W.x := by
    rw [← Category.assoc b, hc]
    exact (F i).left _ hy
  have hq : W.point ≫ l = b ≫ w := by
    apply hf.hom_ext
    · rw [Category.assoc, ← hu, Category.assoc, he, ← Category.assoc b, hm]
      exact W.marked_square.w
    rw [Category.assoc, hp, ← Category.assoc, show W.point ≫ q₁ = 𝟙 _ from W.section_eq,
      Category.id_comp, Category.assoc, hs, Category.comp_id]
  refine ⟨u, l, hu', hl, hp, hu, hq, ?_⟩
  rw [← hl, ← Category.assoc, hq, Category.assoc, hd]

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
