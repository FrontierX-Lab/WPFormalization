import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceNodeProjection
import Mathlib.RingTheory.PolynomialAlgebra

/-! Restricting a basic open of the relative line to its closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Polynomial TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

attribute [local instance] Polynomial.algebra Algebra.TensorProduct.rightAlgebra

variable {V k A U : Type} [CommRing V] [Field k] [CommRing A] [CommRing U]
    [Algebra V k] [Algebra V A] [Algebra V[X] A] [IsScalarTower V V[X] A]
    [Algebra k U] [Algebra k[X] U] [IsScalarTower k k[X] U]
    (p : V[X]) [IsLocalization.Away p A] [IsLocalization.Away (p.map (algebraMap V k)) U]

omit [Algebra V A] [IsScalarTower V V[X] A] [Algebra k U] [IsScalarTower k k[X] U] in
include p in
theorem basic_map (h : Surjective (algebraMap V k)) :
    ∃ _ : Algebra A U, Surjective (algebraMap A U) ∧
      ∀ b : V[X], algebraMap A U (algebraMap V[X] A b) =
        algebraMap k[X] U (b.map (algebraMap V k)) := by
  let M := Submonoid.powers p
  let f := algebraMap V[X] k[X]
  let _ : IsLocalization (M.map f) U := by
    unfold M
    rw [Submonoid.map_powers]
    exact inferInstanceAs (IsLocalization.Away (p.map (algebraMap V k)) U)
  let j : A →+* U := IsLocalization.map U f (Submonoid.le_comap_map M)
  have hf : Surjective f := map_surjective _ h
  exact ⟨j.toAlgebra,IsLocalization.map_surjective_of_surjective M A (g := f) U hf,
    fun b => IsLocalization.map_eq (Submonoid.le_comap_map M) b⟩


variable [Algebra A U]
    (he : ∀ b : V[X], algebraMap A U (algebraMap V[X] A b) =
      algebraMap k[X] U (b.map (algebraMap V k)))

include p he in
theorem basic_pullback :
    IsPullback (Spec.algebraMap A U) (Spec.algebraMap k U)
      (Spec.algebraMap V A) (Spec.algebraMap V k) := by
  let _ : Algebra V U := ((algebraMap k U).comp (algebraMap V k)).toAlgebra
  let _ : IsScalarTower V k U := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra V[X] U := ((algebraMap k[X] U).comp (algebraMap V[X] k[X])).toAlgebra
  let _ : IsScalarTower V[X] k[X] U := .of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower V[X] A U := .of_algebraMap_eq fun b => (he b).symm
  let _ : IsScalarTower V A U := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply V V[X] A,he]
    change algebraMap k U (algebraMap V k r) =
      algebraMap k[X] U ((C r).map (algebraMap V k))
    rw [map_C,IsScalarTower.algebraMap_apply k k[X] U]
    rfl
  let _ : IsScalarTower V k[X] U := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply V k k[X], ← IsScalarTower.algebraMap_apply k k[X] U,
      ← IsScalarTower.algebraMap_apply V k U]
  have h : Algebra.IsPushout V[X] k[X] A U := by
    rw [← Algebra.isLocalization_iff_isPushout (Submonoid.powers p) A]
    change IsLocalization ((Submonoid.powers p).map (algebraMap V[X] k[X])) U
    rw [Submonoid.map_powers]
    exact inferInstanceAs (IsLocalization.Away (p.map (algebraMap V k)) U)
  have : Algebra.IsPushout V A k U :=
    (Algebra.IsPushout.comp_iff V V[X] k k[X]).mpr h.symm
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout V A k U)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
