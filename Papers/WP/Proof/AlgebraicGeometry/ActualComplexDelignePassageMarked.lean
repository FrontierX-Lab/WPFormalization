import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageVertical

/-! Transport a marking through both cartesian comparisons and a base change. -/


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


theorem on_span {S T U W : Scheme.{0}} {q : T ⟶ k} {q' : S ⟶ k}
    {H : StableMarkedCurveFamily T g n} {H' : StableMarkedCurveFamily S g n}
    (A' : MarkedChartSpan q q' H H' W) (v : U ⟶ A'.curve)
    (b : U ⟶ W) (hb : v ≫ A'.projection = b) (t : Fin n) :
    v ≫ A'.toLeft = (b ≫ A'.left) ≫ H.prestable.marks t ↔
      v ≫ A'.toRight = (b ≫ A'.right) ≫ H'.prestable.marks t := by
  have he : (b ≫ A'.marks t) ≫ A'.projection = b := by
    rw [Category.assoc, A'.section_eq, Category.comp_id]
  have hl : (b ≫ A'.marks t) ≫ A'.toLeft = (b ≫ A'.left) ≫ H.prestable.marks t := by
    rw [Category.assoc, A'.leftMarks, Category.assoc]
  have hr' : (b ≫ A'.marks t) ≫ A'.toRight = (b ≫ A'.right) ≫ H'.prestable.marks t := by
    rw [Category.assoc, A'.rightMarks, Category.assoc]
  rw [← hl, ← hr']
  constructor
  · intro h
    rw [A'.leftCart.hom_ext h (hb.trans he.symm)]
  intro h
  rw [A'.rightCart.hom_ext h (hb.trans he.symm)]

theorem marked {U : Scheme.{0}} (r : U ⟶ pullback L M) (a : U ⟶ pullback pr p)
    (ha : r ≫ place F R i j = a ≫ ρ) (t : Fin n) :
    letI := reduced_piece Q i
    let m := (r ≫ B₁) ≫ (E₁).left
    m ≫ mark hr (Q.family i) = m ≫ (drop hr (Q.family i)).old.prestable.marks t ↔
      a = (a ≫ σ) ≫ (G).prestable.marks t := by
  let _ := reduced_piece Q i
  have hl := on_span E₁ ((r ≫ B₁) ≫ F.carrier i) (r ≫ B₁)
    (by rw [Category.assoc, F.carrier_base, Category.comp_id]) t
  have hr' := on_span E₂ (r ≫ relay F R i j) (r ≫ V₁)
    (by rw [Category.assoc, relay_base]) t
  rw [Category.assoc, F.carrier_left, ← Category.assoc (r ≫ B₁) (E₁).left] at hl
  rw [Category.assoc, relay_left, ← Category.assoc r B₁] at hr'
  have he : (a ≫ σ) ≫ p = (r ≫ V₁) ≫ (E₂).right := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← ha, Category.assoc,
      place_base, Category.assoc]
  have hu : ((a ≫ σ) ≫ (G).prestable.marks t) ≫ ρ =
      ((r ≫ V₁) ≫ (E₂).right) ≫ (P.family j).family.prestable.marks t := by
    rw [Category.assoc, show (G).prestable.marks t ≫ ρ = _ from
      cartesianMarks_fst _ p _ (P.family j).family.prestable.section_eq t,
      ← Category.assoc, he]
  refine hl.trans (?_ : _ ↔ a = _)
  have h' : (r ≫ B₁) ≫ (E₁).right = (r ≫ V₁) ≫ (E₂).left := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  rw [h']
  rw [Category.assoc (r ≫ B₁) (F.carrier i)]
  refine hr'.trans ?_
  rw [Category.assoc, ← hu]
  change r ≫ place F R i j = _ ↔ _
  rw [ha]
  constructor
  · intro h
    apply pullback.hom_ext h
    rw [Category.assoc, show (G).prestable.marks t ≫ σ = 𝟙 _ from
      (G).prestable.section_eq t, Category.comp_id]
  exact fun h => congrArg (· ≫ ρ) h

end Passage
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
