import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartBaseChange
import Mathlib.Algebra.Category.Ring.Constructions

/-! The actual affine cover changed over the relative ground is the
same affine tensor product as changing the original chart itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry

variable (R S A B : Type) [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "SA" => S ⊗[R] A
local notation "SB" => S ⊗[R] B

/-- The actual changed map from the original affine chart to its cover. -/
def affineRelativeCoverBaseChangeMap : SA →ₐ[R] SB :=
  Algebra.TensorProduct.map (AlgHom.id R S) (IsScalarTower.toAlgHom R A B)

@[simp]
theorem affineRelativeCoverBaseChangeMap_tmul (s : S) (a : A) :
    affineRelativeCoverBaseChangeMap R S A B (s ⊗ₜ[R] a) =
      s ⊗ₜ[R] algebraMap A B a := rfl

/-- The new coefficient action is the one from the literal changed cover map. -/
@[instance_reducible]
def affineRelativeCoverBaseChangeAlgebra : Algebra SA SB :=
  (affineRelativeCoverBaseChangeMap R S A B).toRingHom.toAlgebra

attribute [local instance] affineRelativeCoverBaseChangeAlgebra

private def originalChartToChangedCover : A →+* SB :=
  (algebraMap B SB).comp (algebraMap A B)

local instance originalChartAlgebraOnChangedCover : Algebra A SB :=
  (originalChartToChangedCover R S A B).toAlgebra

local instance originalChartCoverTower : IsScalarTower A B SB :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance originalChartChangeTower : IsScalarTower A SA SB :=
  IsScalarTower.of_algebraMap_eq fun a => by
    change (1 : S) ⊗ₜ[R] algebraMap A B a = affineRelativeCoverBaseChangeMap R S A B (1 ⊗ₜ[R] a)
    rw [affineRelativeCoverBaseChangeMap_tmul]

/-- The square of actual rings for the cover and the affine ground change
is itself a pushout. -/
theorem affineRelativeCoverBaseChange_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap A SA))
      (CommRingCat.ofHom (algebraMap B SB)) (CommRingCat.ofHom (algebraMap SA SB)) := by
  have hA := (CommRingCat.isPushout_tensorProduct R S A).flip
  have hB := (CommRingCat.isPushout_tensorProduct R S B).flip
  have hB' : IsPushout
      (CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap B SB))
      (CommRingCat.ofHom (algebraMap S SB)) := by
    change IsPushout (CommRingCat.ofHom ((algebraMap A B).comp (algebraMap R A))) _ _ _
    have hMap : (algebraMap A B).comp (algebraMap R A) = algebraMap R B :=
      RingHom.ext fun x => (IsScalarTower.algebraMap_apply R A B x).symm
    rw [hMap]
    exact hB
  have hS : CommRingCat.ofHom (algebraMap S SA) ≫ CommRingCat.ofHom (algebraMap SA SB) =
      CommRingCat.ofHom (algebraMap S SB) := by
    apply CommRingCat.hom_ext
    ext s
    change affineRelativeCoverBaseChangeMap R S A B (s ⊗ₜ[R] (1 : A)) = s ⊗ₜ[R] (1 : B)
    rw [affineRelativeCoverBaseChangeMap_tmul, map_one]
  rw [← hS] at hB'
  have hA' : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (algebraMap B SB) =
      CommRingCat.ofHom (algebraMap A SA) ≫ CommRingCat.ofHom (algebraMap SA SB) := by
    apply CommRingCat.hom_ext
    ext a
    change (1 : S) ⊗ₜ[R] algebraMap A B a = affineRelativeCoverBaseChangeMap R S A B (1 ⊗ₜ[R] a)
    rw [affineRelativeCoverBaseChangeMap_tmul]
  exact hB'.of_left hA' hA

private theorem actualAffineRelativeCoverAlgebraPushout : Algebra.IsPushout A SA B SB :=
  CommRingCat.isPushout_iff_isPushout.mp (affineRelativeCoverBaseChange_isPushout R S A B).flip

/-- The same actual scalar-extended cover in the two affine coordinates. -/
def affineRelativeCoverBaseChangeEquiv : SA ⊗[A] B ≃ₐ[SA] SB := by
  letI := actualAffineRelativeCoverAlgebraPushout R S A B
  exact Algebra.IsPushout.equiv A SA B SB

/-- The two coordinate descriptions agree on each original chart and
cover coefficient. -/
theorem affineRelativeCoverBaseChangeEquiv_tmul (s : S) (a : A) (b : B) :
    affineRelativeCoverBaseChangeEquiv R S A B ((s ⊗ₜ[R] a) ⊗ₜ[A] b) =
      s ⊗ₜ[R] (algebraMap A B a * b) := by
  let := actualAffineRelativeCoverAlgebraPushout R S A B
  rw [affineRelativeCoverBaseChangeEquiv, Algebra.IsPushout.equiv_tmul]
  change affineRelativeCoverBaseChangeMap R S A B (s ⊗ₜ[R] a) * (1 ⊗ₜ[R] b) = _
  rw [affineRelativeCoverBaseChangeMap_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The changed affine chart map is étale whenever the original cover is étale. -/
theorem affineRelativeCoverBaseChangeMap_etale (h : (algebraMap A B).Etale) :
    (algebraMap SA SB).Etale := by
  have hp := (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff
    (P := @RingHom.Etale)).mpr RingHom.Etale.isStableUnderBaseChange
  exact hp.1 (affineRelativeCoverBaseChange_isPushout R S A B).flip h


end WP.AlgebraicGeometry
