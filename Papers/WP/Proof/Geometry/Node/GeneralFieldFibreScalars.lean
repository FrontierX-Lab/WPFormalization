import Papers.WP.Proof.Geometry.Node.ScalarPolynomialCharts

/-! Literal fibres of the unchanged K-family at arbitrary field maps K[T]→L.
The restriction rho|K and all scalar conventions are actual constructions. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFieldFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

def groundMap : K →+* L := ρ.comp Polynomial.C
def scalarValue : L := ρ X
abbrev pointAlgebra : Algebra (Polynomial K) L := ρ.toAlgebra
abbrev groundAlgebra : Algebra K L := (groundMap K L ρ).toAlgebra

theorem scalarTower :
    letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
    letI : Algebra K L := groundAlgebra K L ρ
    IsScalarTower K (Polynomial K) L := by
  let : Algebra (Polynomial K) L := pointAlgebra K L ρ
  let : Algebra K L := groundAlgebra K L ρ
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem rho_eq_eval : ρ = Polynomial.eval₂RingHom (groundMap K L ρ) (scalarValue K L ρ) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    exact (Polynomial.eval₂_C _ _).symm
  · exact (Polynomial.eval₂_X _ _).symm

def coefficientPlaneMap : Polynomial (Polynomial K) →+* Polynomial (Polynomial L) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (groundMap K L ρ))

@[simp] theorem coefficientPlaneMap_inner : coefficientPlaneMap K L ρ (NodeAlgebra.innerX K) =
    NodeAlgebra.innerX L := by
  simp [coefficientPlaneMap, NodeAlgebra.innerX]
@[simp] theorem coefficientPlaneMap_outer : coefficientPlaneMap K L ρ (NodeAlgebra.outerY K) =
    NodeAlgebra.outerY L := by
  simp [coefficientPlaneMap, NodeAlgebra.outerY]
@[simp] theorem coefficientPlaneMap_constant (a : K) : coefficientPlaneMap K L ρ (C (C a)) =
    C (C (groundMap K L ρ a)) := by simp [coefficientPlaneMap]

def fieldPoint : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (Polynomial K)) :=
  Spec.map (CommRingCat.ofHom ρ)

abbrev Fibre := pullback (ProjectiveSmoothing.structureMorphism K) (fieldPoint K L ρ)
def toTotal : Fibre K L ρ ⟶ ProjectiveSmoothing.totalScheme K := pullback.fst _ _
def structureMorphism : Fibre K L ρ ⟶ Spec (CommRingCat.of L) := pullback.snd _ _

@[reassoc] theorem base_square : toTotal K L ρ ≫ ProjectiveSmoothing.structureMorphism K =
    structureMorphism K L ρ ≫ fieldPoint K L ρ := pullback.condition

@[reassoc] theorem fieldPoint_ground : fieldPoint K L ρ ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) =
      Spec.map (CommRingCat.ofHom (groundMap K L ρ)) := by
  rw [fieldPoint, ← Spec.map_comp]
  rfl

@[reassoc] theorem ground_square : toTotal K L ρ ≫ ProjectiveSmoothing.groundMorphism K =
    structureMorphism K L ρ ≫ Spec.map (CommRingCat.ofHom (groundMap K L ρ)) := by
  rw [ProjectiveSmoothing.groundMorphism, base_square_assoc, fieldPoint_ground]

end WP.Geometry.GeneralFieldFibre
