import Papers.WP.Proof.Geometry.Node.ProjectiveConicPositiveO1
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist
import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal

/-! The original homogeneous section, as an actual global module arrow. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.ProjectiveConicO1

private theorem actualUnitArrow_of_value_app {X : Scheme.{0}} {M : X.Modules} (z : Γ(M, ⊤)) :
    (globalHomEquiv X (unit X) M ((unitSectionEquiv X M ⊤).symm z)).app ⊤ (1 : Γ(X, ⊤)) =
      z := by
  let e := globalHomEquiv X (unit X) M
  let f := unitSectionEquiv X M ⊤
  change f (e.symm (e (f.symm z))) = z
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ → σ) [GradedRing G] (x : Fin 3 → A) (hx : ∀ i, x i ∈ G 1)

/-- The actual homogeneous coordinate as a global arrow from the
original structure module to the original positive line. -/
def actualHomogeneousCoordinateArrow (i : Fin 3) : unit (Proj G) ⟶ positiveSheaf G x hx :=
  globalHomEquiv (Proj G) _ _ ((unitSectionEquiv (Proj G) _ ⊤).symm
    (homogeneousSection G x hx i))

theorem actualHomogeneousCoordinateArrow_value (i : Fin 3) :
    (actualHomogeneousCoordinateArrow G x hx i).app ⊤ (1 : Γ(Proj G, ⊤)) =
      homogeneousSection G x hx i :=
  actualUnitArrow_of_value_app (homogeneousSection G x hx i)

end WP.Geometry.ProjectiveConicO1
