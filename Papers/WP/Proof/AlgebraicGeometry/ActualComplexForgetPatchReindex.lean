import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchSmoothOpen

/-! The transported position agrees with the actual contraction of the new mark. -/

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

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "G" => Arrow.branch (gate D R hx)

theorem transported {y : Model e} (hy : y ∈ (Q D.i).coordinates.domain)
    (hv : D.liftable R hx y) (ht : F.onChart D.i y ∈ (G).change.source)
    {p : Model d} (hp : (G).change (F.onChart D.i y) = p) :
    ∃ a : P.curve J (F.onChart D.i y) ⟶ P.curve j p,
      (F.fixed D.i hy a).point ≫ pullback.fst (P.family j).family.prestable.projection
        ((P j).coordinates.point p) = D.route R hx y ≫ D.place R := by
  let b := D.route R hx y
  let w := b ≫ V
  let v := b ≫ D.relay R
  obtain ⟨hb,hw⟩ := D.route_spec R hx hv
  have hl : w ≫ M = (P J).coordinates.point (F.onChart D.i y) := by
    rw [show w = D.route R hx y ≫ V from rfl,hw]
    exact (G).left _ ht
  have hr' : w ≫ (A).span.right = (P j).coordinates.point p := by
    rw [show w = D.route R hx y ≫ V from rfl,hw,← hp]
    exact (G).right _ ht
  let a := Position.reindexed (A).span w hl hr'
  let t := (F.fixed D.i hy a).point ≫ a.iso.inv
  have ha : t ≫ (P.curve J (F.onChart D.i y)).prestable.projection = 𝟙 _ := by
    rw [show t = _ ≫ a.symm.iso.hom from rfl,Category.assoc,a.symm.hom_over]
    exact (F.fixed D.i hy a).section_eq
  have he : t ≫ pullback.fst (P.family J).family.prestable.projection
      ((P J).coordinates.point (F.onChart D.i y)) = v ≫ (A).span.toLeft := by
    rw [show v = D.route R hx y ≫ D.relay R from rfl,
      Category.assoc (D.route R hx y),D.relay_left,← Category.assoc (D.route R hx y),hb,
      ← F.fixed_position _ hy a]
    exact Category.assoc _ _ _
  have h := Position.reindexed_single (A).span w hl hr' v
    ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (D.relay_base R))) t ha he
  refine ⟨a,?_⟩
  change (_ ≫ a.iso.inv) ≫ a.iso.hom ≫ _ = (b ≫ D.relay R) ≫ (A).span.toRight at h
  rw [Category.assoc,Iso.inv_hom_id_assoc,Category.assoc] at h
  exact h
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
