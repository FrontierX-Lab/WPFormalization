import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameCoordinate

/-! For a fixed map of logarithmic lines all powers use the same transition scalar. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology WP.Geometry.GroundSections
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ}
    {G : StableMarkedCurveFamily (pt R) g n}
open Deligne.Coefficients

local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "O" => charts G
variable {i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size}
    {t : Point G.prestable.curve}

variable {T : Type} [CommRing T]
    {H : StableMarkedCurveFamily (pt T) g n}
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase H).size}
    {y : Point H.prestable.curve}
local notation "B" => actualStableLogarithmicFiniteFrames_arbitraryBase H
local notation "P" => charts H
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
variable (f : H.prestable.curve ⟶ G.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (L G) ≅ L H)

def lineUnit (hi : inFrame G (y ≫ f) i) (hj : inFrame H y j) : ℂˣ :=
  let V := f ⁻¹ᵁ (charts G i) ⊓ charts H j
  let k := Coefficients.multiplier (charts G) (A).frame f b (A).covers
    (charts H) (B).frame (i := i) (j := j) (V := V) le_rfl inf_le_left inf_le_right
  Units.map (actualMarkedOpenEvaluation y V (fun _ h => ⟨hi h,hj h⟩)).toMonoidHom k

theorem reading_along (hi : inFrame G (y ≫ f) i) (hj : inFrame H y j)
    (v : actualStablePowerPiece G d) (w : actualStablePowerPiece H d)
    (h : actualRankOneSectionRing_pullbackToFrames (charts G) (A).frame f b (A).covers
      (charts H) (B).frame (B).covers v.val = w.val) :
    reading H w j y = (lineUnit f b hi hj : ℂ) ^ d * reading G v i (y ≫ f) := by
  let V := f ⁻¹ᵁ (charts G i) ⊓ charts H j
  have hk : (V) ≤ f ⁻¹ᵁ (charts G i) := inf_le_left
  have hm : (V) ≤ charts H j := inf_le_right
  have ht : ⊤ ≤ y ⁻¹ᵁ (V) := fun _ h => ⟨hi h,hj h⟩
  have he := Coefficients.pulled_value (charts G) (A).frame f b (A).covers
    (charts H) (B).frame (B).covers (i := i) le_rfl hk hm d v.val v.property
  rw [h] at he
  have ha := congrArg (actualMarkedOpenEvaluation y (V) ht) he
  rw [map_mul,map_pow,eval_along f hk ht hi,coord_read hm ht,coord_read le_rfl hi] at ha
  exact ha

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
