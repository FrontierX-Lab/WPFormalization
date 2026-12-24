import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageSpecialize
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNodalOrbits

/-! A regular moving point lands in the smooth locus after changing charts. -/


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


open Deligne.Adjunction SmoothingDensity
local notation "o" => IsLocalRing.closedPoint ℂ

theorem regular_target {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (h : F.regularPoint i y hy)
    (u : P.curve J (F.onChart i y) ⟶ C) :
    SmoothAt C.prestable.projection ((F.fixed i hy u).point o) := by
  rw [F.fixed_change i hy u, Scheme.Hom.comp_apply]
  obtain ⟨U, l, hl, a, ha, hs⟩ := h
  refine ⟨U, l ≫ u.iso.hom, inferInstance, a, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, ha]
  rw [Category.assoc, u.hom_over]
  exact hs

set_option maxHeartbeats 1200000 in
-- Identify the point in the twice changed family at a single comparison point.
theorem target_smooth {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (h : F.regularPoint i y hy)
    (γ : Point (pullback L M)) (q : Point (pullback pr p))
    (hc : γ ≫ B₁ = (F i).point y) (hq : γ ≫ place F R i j = q ≫ ρ) :
    letI := (G).prestable.lfp
    q o ∈ (G).prestable.projection.smoothLocus := by
  let _ := reduced_piece Q i
  let _ := (G).prestable.lfp
  let z := q ≫ σ
  obtain ⟨f, hf, he, hw⟩ := bridge_path F R i j p γ q hq _ _
    (IsPullback.of_hasPullback σ z) (graphPoint G q) (graph_snd G q) (graph_fst G q)
  obtain ⟨u, _, _, _, _, _, _, hv⟩ := specialize_route F R i j p γ hy γ q (𝟙 _) z hq
    (Category.id_comp _) ((Category.id_comp _).trans hc)
    (Category.id_comp _) f hw hf he
  rw [Category.id_comp] at hv
  rw [hv, Scheme.Hom.comp_apply]
  exact (Submersion.fibre_smooth_iff G z _).mp (regular_target F i hy h u)

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
