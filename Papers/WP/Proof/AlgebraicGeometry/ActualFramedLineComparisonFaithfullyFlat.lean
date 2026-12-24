import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineComparisonFaithfullyFlatDescent
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The original framed affine line isomorphism descends from the true
faithfully flat comparison that preserves its fundamental maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]

private def scalarFrame {M : Type} [AddCommGroup M] [Module R M] (F : R ≃ₗ[R] M) :
    S ≃ₗ[S] S ⊗[R] M :=
  (AlgebraTensorModule.rid R S S).symm ≪≫ₗ AlgebraTensorModule.congr (LinearEquiv.refl S S) F

omit [Module.FaithfullyFlat R S] in
private theorem scalarFrame_apply {M : Type} [AddCommGroup M] [Module R M]
    (F : R ≃ₗ[R] M) (s : S) :
    scalarFrame R S F s = s ⊗ₜ[R] F 1 := by
  rw [scalarFrame, LinearEquiv.trans_apply, AlgebraTensorModule.rid_symm_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]

omit [Module.FaithfullyFlat R S] in
private theorem scalarFrame_algebraMap_inverse {M : Type} [AddCommGroup M] [Module R M]
    (F : R ≃ₗ[R] M) (m : M) :
    scalarFrame R S F (algebraMap R S (F.symm m)) = (1 : S) ⊗ₜ[R] m := by
  rw [scalarFrame_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  rw [← F.map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]

private theorem endomorphism_mul (E : S ≃ₗ[S] S) (x : S) : E x = x * E 1 := by
  have h := E.map_smul x (1 : S)
  simpa only [smul_eq_mul, mul_one] using h

set_option maxHeartbeats 1600000 in
-- Extract the true frame unit, descend it across the actual tensor square, and reassemble the original maps.
/-- A faithfully flat comparison of two original framed lines that
preserves the actual fundamental inputs descends to an original
comparison preserving those same inputs, when one original coefficient
is regular. -/
theorem exists_actualFramedLineComparison_of_faithfullyFlat
    {D M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (F : R ≃ₗ[R] M) (G : R ≃ₗ[R] N) (p : D → M) (q : D → N)
    (d : D) (hd : IsRegular (F.symm (p d)))
    (E : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (he : ∀ x : D, E ((1 : S) ⊗ₜ[R] p x) = (1 : S) ⊗ₜ[R] q x) :
    ∃ e : M ≃ₗ[R] N, ∀ x : D, e (p x) = q x := by
  let F₁ := scalarFrame R S F
  let G₁ := scalarFrame R S G
  let E₁ := F₁ ≪≫ₗ E ≪≫ₗ G₁.symm
  have h : E₁.symm 1 * E₁ 1 = 1 :=
    (endomorphism_mul S E₁ (E₁.symm 1)).symm.trans (E₁.apply_symm_apply 1)
  let c : Sˣ := ⟨E₁ 1, E₁.symm 1, (mul_comm _ _).trans h, h⟩
  let p₀ := F.symm ∘ p
  let q₀ := G.symm ∘ q
  have hc (x : D) : algebraMap R S (q₀ x) = (c : S) * algebraMap R S (p₀ x) := by
    have hM : F₁ (algebraMap R S (p₀ x)) = (1 : S) ⊗ₜ[R] p x :=
      scalarFrame_algebraMap_inverse R S F _
    have hN : G₁ (algebraMap R S (q₀ x)) = (1 : S) ⊗ₜ[R] q x :=
      scalarFrame_algebraMap_inverse R S G _
    have hE : E₁ (algebraMap R S (p₀ x)) = algebraMap R S (q₀ x) := by
      change G₁.symm (E (F₁ (algebraMap R S (p₀ x)))) = _
      rw [hM, he, ← hN, LinearEquiv.symm_apply_apply]
    rw [← hE, endomorphism_mul]
    exact mul_comm _ _
  obtain ⟨u, hu, _⟩ := actualAffineLineUnitComparison_of_regularValue_descends R S
    p₀ q₀ d hd c hc
  let e := F.symm ≪≫ₗ LinearEquiv.smulOfUnit (M := R) u ≪≫ₗ G
  refine ⟨e, fun x ↦ G.symm.injective ?_⟩
  change G.symm (G ((u : R) * p₀ x)) = q₀ x
  rw [LinearEquiv.symm_apply_apply]
  exact (hu.2 x).symm

set_option maxHeartbeats 1300000 in
-- Faithful scalar extension detects the nonzero coefficient before applying regular-value descent.
/-- On an original integral affine ground, a nonzero target input
suffices to descend the exact framed comparison. -/
theorem exists_actualFramedLineComparison_of_faithfullyFlat_and_nonzero [IsDomain R]
    {D M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (F : R ≃ₗ[R] M) (G : R ≃ₗ[R] N) (p : D → M) (q : D → N)
    (d : D) (hd : q d ≠ 0)
    (E : S ⊗[R] M ≃ₗ[S] S ⊗[R] N)
    (he : ∀ x : D, E ((1 : S) ⊗ₜ[R] p x) = (1 : S) ⊗ₜ[R] q x) :
    ∃ e : M ≃ₗ[R] N, ∀ x : D, e (p x) = q x := by
  have hp : F.symm (p d) ≠ 0 := by
    intro hh
    have h₀ : p d = 0 := F.symm.injective (hh.trans F.symm.map_zero.symm)
    have h₁ : (1 : S) ⊗ₜ[R] q d = 0 := by simpa only [h₀, tmul_zero, map_zero] using (he d).symm
    have h₂ : scalarFrame R S G (algebraMap R S (G.symm (q d))) = 0 :=
      (scalarFrame_algebraMap_inverse R S G _).trans h₁
    apply hd
    apply G.symm.injective
    rw [G.symm.map_zero]
    apply FaithfulSMul.algebraMap_injective R S
    rw [map_zero]
    exact (scalarFrame R S G).injective (h₂.trans (scalarFrame R S G).map_zero.symm)
  exact exists_actualFramedLineComparison_of_faithfullyFlat R S F G p q d
    (isRegular_iff_ne_zero'.mpr hp) E he

end WP.AlgebraicGeometry.MarkedCurves
