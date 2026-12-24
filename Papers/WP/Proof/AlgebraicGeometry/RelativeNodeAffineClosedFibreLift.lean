import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAffineFibreChartLift
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The closed fibre of the lifted standard étale chart is its literal quotient over the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct

namespace WP.AlgebraicGeometry

/-- A chart of the original closed fibre lifts to a standard étale chart with that exact
closed fibre and the same pullback of every original affine function. -/
theorem relativeNodeAffineClosedFibreChartLift
    {R A U : Type} [CommRing R] [CommRing A] [CommRing U] [Algebra R A]
    (m : Ideal R) [Algebra (R ⧸ m) U] [Algebra (A ⧸ m.map (algebraMap R A)) U]
    [IsScalarTower (R ⧸ m) (A ⧸ m.map (algebraMap R A)) U]
    [Etale (A ⧸ m.map (algebraMap R A)) U] (x : PrimeSpectrum U) :
    ∃ d ∉ x.asIdeal, ∃ Q : StandardEtalePair A,
      letI : Algebra R Q.Ring := ((algebraMap A Q.Ring).comp (algebraMap R A)).toAlgebra
      ∃ e : (Q.Ring ⧸ m.map (algebraMap R Q.Ring)) ≃ₐ[R ⧸ m] Localization.Away d,
        (∀ a : A, e (Ideal.Quotient.mk (m.map (algebraMap R Q.Ring)) (algebraMap A Q.Ring a)) =
          algebraMap U (Localization.Away d)
            (algebraMap (A ⧸ m.map (algebraMap R A)) U (Ideal.Quotient.mk _ a))) ∧
        ∃ y : PrimeSpectrum (Localization.Away d),
          PrimeSpectrum.comap (algebraMap U (Localization.Away d)) y = x := by
  let K := R ⧸ m
  let I := m.map (algebraMap R A)
  let V := A ⧸ I
  obtain ⟨d, hd, Q, ⟨eV⟩, y, hy⟩ := relativeNodeAffineFibreChartLift (A := A) m x
  let T := Localization.Away d
  let B := Q.Ring
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq
    (R := R) (S := A) (A := B) fun _ => rfl
  let J := m.map (algebraMap R B)
  let J' := I.map (algebraMap A B)
  have hJ : J = J' := by
    change m.map (algebraMap R B) = (m.map (algebraMap R A)).map (algebraMap A B)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A B]
  let e₁ := Ideal.quotientEquivAlgOfEq R hJ
  let e₂ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  let e₃ := e₁.toRingEquiv.trans ((e₂.trans eV).toRingEquiv)
  have he₃ (a : A) : e₃ (Ideal.Quotient.mk J (algebraMap A B a)) =
      algebraMap U T (algebraMap V U (Ideal.Quotient.mk I a)) := by
    change eV ((1 : V) ⊗ₜ[A] algebraMap A B a) = _
    rw [← Algebra.TensorProduct.algebraMap_apply']
    change eV (algebraMap V (V ⊗[A] B) (Ideal.Quotient.mk I a)) = _
    rw [eV.commutes, IsScalarTower.algebraMap_apply V U T]
  let e : (B ⧸ J) ≃ₐ[K] T := {
    __ := e₃
    commutes' := fun k => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective k
      change e₃ (Ideal.Quotient.mk J (algebraMap R B r)) =
        algebraMap K T (Ideal.Quotient.mk m r)
      rw [IsScalarTower.algebraMap_apply R A B, he₃,
        IsScalarTower.algebraMap_apply K U T, IsScalarTower.algebraMap_apply K V U]
      rfl }
  exact ⟨d, hd, Q, e, he₃, y, hy⟩

end WP.AlgebraicGeometry
