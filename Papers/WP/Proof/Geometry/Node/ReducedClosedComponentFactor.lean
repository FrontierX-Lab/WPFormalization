import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! A morphism from a reduced scheme factors through a closed subscheme
when its actual image is contained in that closed image. The pullback
projection is a surjective closed immersion onto a reduced target. -/
noncomputable section
namespace WP.Geometry.ReducedClosedFactor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X Y Z : Scheme.{u}} (i : X ⟶ Z) (g : Y ⟶ Z)
  [IsClosedImmersion i] [IsReduced Y]
  (H : Set.range g ⊆ Set.range i)

include H in
theorem projection_surjective : Surjective (pullback.snd i g) := by
  constructor
  rw [← Set.range_eq_univ, Scheme.Pullback.range_snd]
  exact Set.preimage_eq_univ_iff.mpr H

include H in
theorem projection_isIso : IsIso (pullback.snd i g) := by
  let : Surjective (pullback.snd i g) := projection_surjective i g H
  exact isIso_of_isClosedImmersion_of_surjective (pullback.snd i g)

def lift : Y ⟶ X :=
  letI : IsIso (pullback.snd i g) := projection_isIso i g H
  inv (pullback.snd i g) ≫ pullback.fst i g

@[reassoc] theorem lift_fac : lift i g H ≫ i = g := by
  let : IsIso (pullback.snd i g) := projection_isIso i g H
  rw [lift, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem lift_unique (l : Y ⟶ X) (hl : l ≫ i = g) : l = lift i g H := by
  apply (cancel_mono i).mp
  rw [lift_fac, hl]
end WP.Geometry.ReducedClosedFactor
