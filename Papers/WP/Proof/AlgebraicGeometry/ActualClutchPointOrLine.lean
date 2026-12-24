import Papers.WP.Proof.AlgebraicGeometry.ActualClutchResidualAway
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldGeometry

/-! The actual scheme fibre over the image of the removed point is a point or a projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K

def PointOrLine (f : X ⟶ Y) (a : pt K ⟶ X) : Prop :=
  IsPullback a (𝟙 _) f (a ≫ f) ∨ ∃ j : L ⟶ X, IsPullback j π f (a ≫ f)

theorem pullback_of_subcurve {i : X ⟶ U} {l : Y ⟶ V} [Mono i] [Mono l]
    {f : X ⟶ Y} {k : U ⟶ V} {j : W ⟶ X} {q : W ⟶ Z} {s : Z ⟶ Y}
    (hf : f ≫ l = i ≫ k) (H : IsPullback (j ≫ i) q k (s ≫ l)) :
    IsPullback j q f s := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply (cancel_mono l).mp
    rw [Category.assoc, hf, ← Category.assoc, H.w, Category.assoc]
  · intro B u v hu hv
    apply H.hom_ext _ hv
    rw [← Category.assoc, hu, Category.assoc]
  · intro B u v he
    have e : (u ≫ i) ≫ k = v ≫ s ≫ l := by
      rw [Category.assoc, ← hf, ← Category.assoc, he, Category.assoc]
    refine ⟨H.lift _ _ e,?_,H.lift_snd _ _ _⟩
    apply (cancel_mono i).mp
    rw [Category.assoc,H.lift_fst]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
