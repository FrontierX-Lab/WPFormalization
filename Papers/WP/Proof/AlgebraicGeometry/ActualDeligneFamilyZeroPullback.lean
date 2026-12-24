import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFamilyZero

/-! Compatibility of the zero ideal of any homogeneous logarithmic section
with the literal stable family pullback and marked curve comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

variable {R T : Type} [CommRing R] [CommRing T] {g n d : ℕ}
    (F : StableMarkedCurveFamily (pt R) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X₀" => F.prestable.curve
attribute [local instance] immersion

variable {G : StableMarkedCurveFamily (pt T) g n}
local notation "B" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase

theorem ideal_change (f : G.prestable.curve ⟶ X₀) [QuasiCompact f]
    (b : (Scheme.Modules.pullback f).obj (L F) ≅ L G)
    (v : actualStablePowerPiece F d) (w : actualStablePowerPiece G d)
    (h : actualRankOneSectionRing_pullbackToFrames (charts F) (A).frame f b (A).covers
      (charts G) (B).frame (B).covers v.val = w.val) :
    (ideal F v).comap f = ideal G w := by
  apply zero_natural (charts F) (A).frame (charts G) (B).frame f b (A).covers (B).covers
  rw [section_eq, section_eq]
  exact h

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
