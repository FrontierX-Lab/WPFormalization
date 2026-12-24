import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Unramified.LocalRing

/-! The residue extension at an actual point of an étale scheme map is finite separable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace WP.AlgebraicGeometry

/-- The actual residue map of an étale chart gives a finite separable field extension. -/
theorem etaleStalkResidue_finiteSeparable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [Etale f] :
    let R := Y.presheaf.stalk (f x)
    let B := X.presheaf.stalk x
    letI : Algebra R B := (f.stalkMap x).hom.toAlgebra
    letI : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    Module.Finite (ResidueField R) (ResidueField B) ∧ Algebra.IsSeparable (ResidueField R) (ResidueField B) := by
  intro R B
  let g := (f.stalkMap x).hom
  let : Algebra R B := g.toAlgebra
  let : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom g)
  let : Algebra.EssFiniteType R B := RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f x)
  let : Algebra.FormallyUnramified R B := RingHom.formallyUnramified_algebraMap.mp (FormallyUnramified.stalkMap f x)
  exact ⟨inferInstance, inferInstance⟩

end WP.AlgebraicGeometry
