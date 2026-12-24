import Mathlib.RingTheory.Smooth.Fiber

/-! Flat affine smoothness detected by the smooth locus of the actual local fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Algebra Algebra.TensorProduct TensorProduct
open IsLocalRing

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    [Algebra.FinitePresentation R A] (p : Ideal R) [p.IsPrime]
    (r : Ideal (p.Fiber A)) [r.IsPrime]

private abbrev q := r.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] p.Fiber A)
private abbrev Rp := Localization.AtPrime p
private abbrev Aq := Localization.AtPrime (q p r)

/-- On an actual relative affine scheme, a flat finitely presented map is
smooth at the image of a smooth point in its residue-field fibre. -/
theorem algebra_isSmoothAt_of_smoothAt_localFibre
    (hFibre : Algebra.IsSmoothAt p.ResidueField r) : Algebra.IsSmoothAt R (q p r) := by
  let q := q p r
  let Rp := Rp p
  let Aq := Aq p r
  let Ap := Localization (algebraMapSubmonoid A p.primeCompl)
  let : q.LiesOver p := inferInstance
  let := Localization.AtPrime.algebraOfLiesOver p q
  let i : Ap →ₐ[A] Aq := IsLocalization.liftAlgHom (M := algebraMapSubmonoid A p.primeCompl)
      (f := Algebra.ofId _ _) (by
        rintro ⟨_, x, hx, rfl⟩
        simpa using! IsLocalization.map_units (M := q.primeCompl) Aq
          ⟨algebraMap _ _ x, by simp_all [q.over_def p]⟩)
  let : Algebra Ap Aq := i.toRingHom.toAlgebra
  let : IsScalarTower A Ap Aq := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let : IsScalarTower R Ap Aq := .to₁₃₄ _ A _ _
  let : IsScalarTower Rp Ap Aq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  let : IsLocalization (algebraMapSubmonoid Ap q.primeCompl) Aq :=
    .isLocalization_of_submonoid_le _ _ (algebraMapSubmonoid A p.primeCompl) _
    (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  let : FinitePresentation Rp Ap := by
    let : Algebra.IsPushout R Rp A Ap := .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv R Rp A Ap)
  let m := maximalIdeal Rp
  have hEq : p.map (algebraMap R Aq) = m.map (algebraMap Rp Aq) := by
    rw [show m = p.map (algebraMap R Rp) from (Localization.AtPrime.map_eq_maximalIdeal (I := p)).symm,
      Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let e₁ := Ideal.Fiber.localizationAlgEquivQuotient p r
  let e₂ := Ideal.quotientEquivAlgOfEq Rp hEq
  let e₃ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor Aq m
  let e : Localization.AtPrime r ≃ₐ[Rp] p.ResidueField ⊗[Rp] Aq :=
    e₁.trans (e₂.trans (e₃.restrictScalars Rp))
  let e' : Localization.AtPrime r ≃ₐ[p.ResidueField] p.ResidueField ⊗[Rp] Aq :=
    e.extendScalarsOfSurjective (residue_surjective (R := Rp))
  let : FormallySmooth p.ResidueField (Localization.AtPrime r) := hFibre
  let : FormallySmooth p.ResidueField (p.ResidueField ⊗[Rp] Aq) :=
    FormallySmooth.of_equiv (A := Localization.AtPrime r) e'
  let : FormallySmooth Rp Aq := FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Aq) (P := Ap) (algebraMapSubmonoid Ap q.primeCompl)
  exact .comp R Rp Aq

end WP.AlgebraicGeometry
