import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphMovingSquare

/-! Base change of a graph along an arbitrary geometric point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase

variable {g n : ℕ}
    {B : Type} [CommRing B] (C : StableMarkedCurveFamily (pt B) g n) [Smooth C.prestable.projection]
    {R : Type} [CommRing R]
    (a : pt R ⟶ C.prestable.curve)
local notation "b" => a ≫ C.prestable.projection
local notation "s" => graphPoint C a
local notation "Y" => cartesianStableFamily C b
local notation "r" => pullback.fst C.prestable.projection b
local notation "p" => pullback.snd C.prestable.projection b

open WP.Geometry.SectionConormal.Comparison


variable (z : pt ℂ ⟶ pt B)
local notation "Z" => cartesianStableFamily C z
local notation "d" => pullback.fst C.prestable.projection z
local notation "q" => pullback.snd C.prestable.projection z

omit [Smooth C.prestable.projection] in
theorem diagonal_pull (x : pt ℂ ⟶ pt R) (e : x ≫ b = z) :
    ∃ l : (Z).prestable.curve ⟶ (Y).prestable.curve, l ≫ r = d ∧ l ≫ p = q ≫ x ∧
      IsPullback l q p x := by
  subst z
  have he := IsPullback.of_hasPullback C.prestable.projection (x ≫ b)
  let l := pullback.lift (pullback.fst C.prestable.projection (x ≫ b))
    (pullback.snd C.prestable.projection (x ≫ b) ≫ x)
    ((pullback.condition (f := C.prestable.projection) (g := x ≫ b)).trans
      (Category.assoc _ _ _).symm)
  have hl : l ≫ r = pullback.fst C.prestable.projection (x ≫ b) := pullback.lift_fst _ _ _
  have hp : l ≫ p = pullback.snd C.prestable.projection (x ≫ b) ≫ x := pullback.lift_snd _ _ _
  refine ⟨l,hl,hp,?_⟩
  exact IsPullback.of_right (hl.symm ▸ he) hp (IsPullback.of_hasPullback _ _)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Adjunction
