import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAmbientFibreAlgebraMap
import Mathlib.RingTheory.Localization.Ideal

/-! Relative fibre coordinates restrict through the actual localization of the original affine family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra

namespace WP.AlgebraicGeometry

/-- The literal quotient coordinate map induced by a localization, over the unchanged residue coefficient algebra. -/
def relativeNodeLocalizedFibreHom {R B L : Type} [CommRing R] [CommRing B] [CommRing L]
    [Algebra R B] [Algebra R L] [Algebra B L] [IsScalarTower R B L] (m : Ideal R) :
    (B ⧸ m.map (algebraMap R B)) →ₐ[R ⧸ m] (L ⧸ m.map (algebraMap R L)) := by
  let J := m.map (algebraMap R B)
  let J₀ := m.map (algebraMap R L)
  have h : J.map (algebraMap B L) = J₀ := by
    change (m.map (algebraMap R B)).map (algebraMap B L) = m.map (algebraMap R L)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R B L]
  exact (Ideal.quotientMapₐ J₀ (IsScalarTower.toAlgHom R B L)
    (Ideal.map_le_iff_le_comap.mp h.le)).extendScalarsOfSurjective
      (R := R) (S := R ⧸ m) Ideal.Quotient.mk_surjective

@[simp]
theorem relativeNodeLocalizedFibreHom_mk {R B L : Type} [CommRing R] [CommRing B] [CommRing L]
    [Algebra R B] [Algebra R L] [Algebra B L] [IsScalarTower R B L] (m : Ideal R) (a : B) :
    relativeNodeLocalizedFibreHom (B := B) (L := L) m (Ideal.Quotient.mk (m.map (algebraMap R B)) a) =
      Ideal.Quotient.mk (m.map (algebraMap R L)) (algebraMap B L a) := rfl

/-- Localizing the actual total algebra gives a formally étale map on its literal closed fibres. -/
theorem relativeNodeLocalizedFibreHom_formallyEtale {R B L : Type} [CommRing R] [CommRing B] [CommRing L]
    [Algebra R B] [Algebra R L] [Algebra B L] [IsScalarTower R B L]
    (m : Ideal R) (M : Submonoid B) [IsLocalization M L] :
    (relativeNodeLocalizedFibreHom (B := B) (L := L) m).toRingHom.FormallyEtale := by
  let J := m.map (algebraMap R B)
  let J' := J.map (algebraMap B L)
  let J₀ := m.map (algebraMap R L)
  let Q := B ⧸ J
  let T := L ⧸ J'
  have hEq : J' = J₀ := by
    change (m.map (algebraMap R B)).map (algebraMap B L) = m.map (algebraMap R L)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R B L]
  let : Algebra Q T := Ideal.Quotient.algebraQuotientMapQuotient (p := J)
  let M₀ := Algebra.algebraMapSubmonoid Q M
  let : IsLocalization M₀ T := inferInstanceAs
    (IsLocalization (Algebra.algebraMapSubmonoid (B ⧸ J) M) (L ⧸ J'))
  let : FormallyEtale Q T := FormallyEtale.of_isLocalization M₀
  let e := Ideal.quotientEquivAlgOfEq R hEq
  let j := (e.toRingHom.comp (algebraMap Q T))
  have hj : (relativeNodeLocalizedFibreHom (B := B) (L := L) m).toRingHom = j := by
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [hj]
  let : Algebra Q (L ⧸ J₀) := j.toAlgebra
  exact RingHom.formallyEtale_algebraMap.mpr
    (FormallyEtale.of_equiv (show T ≃ₐ[Q] (L ⧸ J₀) from
      { __ := e.toRingEquiv, commutes' := fun _ => rfl }))

end WP.AlgebraicGeometry
