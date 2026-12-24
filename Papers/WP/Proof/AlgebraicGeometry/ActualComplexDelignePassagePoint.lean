import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassage

/-! Represent every comparison by a point of the affine pullback. -/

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

theorem represent {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hx : x ∈ (P j).coordinates.domain)
    (u : P.curve J (F.onChart i y) ⟶ P.curve j x) :
    ∃ w : Point (pullback L M), w ≫ B = (F i).point y ∧
      w ≫ V ≫ N = (P j).coordinates.point x ∧
      w ≫ place F R i j = (F.fixed i hy u).point ≫
        pullback.fst (G).prestable.projection ((P j).coordinates.point x) := by
  obtain ⟨v,hv⟩ := (realizes_iso R (F.mapsChart i hy) hx u).exists
  have h : (F i).point y ≫ L = v ≫ M := ((F i).right _ hy).trans hv.1.symm
  let w := pullback.lift ((F i).point y) v h
  have hb : w ≫ B = (F i).point y := pullback.lift_fst _ _ h
  have hh : w ≫ V = v := pullback.lift_snd _ _ h
  exact ⟨w,hb,by rw [← Category.assoc,hh];exact hv.2.1,
    place_at F R i j hy hx u hb (by rw [hh];exact hv)⟩

theorem evaluate {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    {w : Point (pullback L M)} (hb : w ≫ B = (F i).point y)
    (hr' : w ≫ V ≫ N = (P j).coordinates.point x) :
    ∃ u : P.curve J (F.onChart i y) ⟶ P.curve j x,
      (F.fixed i hy u).point ≫ pullback.fst (G).prestable.projection
        ((P j).coordinates.point x) = w ≫ place F R i j := by
  let v := w ≫ relay F R i j
  have hl : (w ≫ V) ≫ M = (P J).coordinates.point (F.onChart i y) := by
    rw [Category.assoc,← pullback.condition,← Category.assoc,hb]
    exact (F i).right _ hy
  rw [← Category.assoc] at hr'
  let a := Position.reindexed (A).span (w ≫ V) hl hr'
  let t := (F.fixed i hy a).point ≫ a.iso.inv
  have ha : t ≫ (P.curve J (F.onChart i y)).prestable.projection = 𝟙 _ := by
    rw [show t = _ ≫ a.symm.iso.hom from rfl,Category.assoc,a.symm.hom_over]
    exact (F.fixed i hy a).section_eq
  have he : t ≫ pullback.fst (P.family J).family.prestable.projection
      ((P J).coordinates.point (F.onChart i y)) = v ≫ (A).span.toLeft := by
    rw [show v = w ≫ relay F R i j from rfl,
      Category.assoc (w),relay_left,← Category.assoc (w),hb,
      ← F.fixed_position _ hy a]
    exact Category.assoc _ _ _
  have h := Position.reindexed_single (A).span (w ≫ V) hl hr' v
    ((Category.assoc _ _ _).trans (congrArg (w ≫ ·) (relay_base F R i j))) t ha he
  refine ⟨a,?_⟩
  change (_ ≫ a.iso.inv) ≫ a.iso.hom ≫ _ = (w ≫ relay F R i j) ≫ (A).span.toRight at h
  rw [Category.assoc,Iso.inv_hom_id_assoc,Category.assoc] at h
  exact h
end Passage

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
