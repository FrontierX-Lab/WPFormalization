import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowSmoothSites

/-! Transport a moving point through a comparison even over a singular fibre. -/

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

def relay : pullback L M ⟶ (A).span.curve :=
  (A).span.leftCart.lift (B ≫ F.position i) V (by
    rw [Category.assoc,F.position_base]
    exact pullback.condition)

def place : pullback L M ⟶ (P.family j).family.prestable.curve :=
  relay F R i j ≫ (A).span.toRight

theorem relay_left : relay F R i j ≫ (A).span.toLeft = B ≫ F.position i :=
  (A).span.leftCart.lift_fst _ _ _

theorem relay_base : relay F R i j ≫ (A).span.projection = V :=
  (A).span.leftCart.lift_snd _ _ _

theorem place_base :
    place F R i j ≫ (P.family j).family.prestable.projection = V ≫ (A).span.right := by
  rw [place,Category.assoc,(A).span.rightCart.w,← Category.assoc,relay_base F R i j]

theorem place_at {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (hx : x ∈ (P j).coordinates.domain)
    (u : P.curve J (F.onChart i y) ⟶ P.curve j x)
    {w : Point (pullback L M)}
    (hl : w ≫ B = (F i).point y)
    (hf : (P.comparisonOfIso (F.mapsChart i hy) hx u).Factors (A).span (w ≫ V)) :
    w ≫ place F R i j = (F.fixed i hy u).point ≫
      pullback.fst (P.family j).family.prestable.projection ((P j).coordinates.point x) := by
  obtain ⟨_,_,a,ha,hi,hj⟩ := hf
  let t := (F.fixed i hy u).point ≫ u.iso.inv
  have ht : t ≫ (P.curve J (F.onChart i y)).prestable.projection = 𝟙 _ := by
    rw [show t = _ ≫ u.symm.iso.hom from rfl,Category.assoc,u.symm.hom_over]
    exact (F.fixed i hy u).section_eq
  have he : w ≫ relay F R i j = t ≫ a := by
    apply (A).span.leftCart.hom_ext
    · rw [Category.assoc,relay_left,← Category.assoc,hl,Category.assoc,hi]
      exact (F.fixed_position i hy u).symm.trans (Category.assoc _ _ _).symm
    change t ≫ (P.comparisonOfIso (F.mapsChart i hy) hx u).projection = 𝟙 _ at ht
    rw [Category.assoc,relay_base,Category.assoc,ha,← Category.assoc,ht,Category.id_comp]
  rw [place,← Category.assoc,he,Category.assoc,hj]
  change (_ ≫ u.iso.inv) ≫ u.iso.hom ≫ _ = _
  rw [Category.assoc,Iso.inv_hom_id_assoc]

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
