import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The actual fibre quotient on the original local curve and the localization of the actual affine fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open TensorProduct

namespace WP.AlgebraicGeometry

variable {A : Type} [CommRing A] (P J : Ideal A) [P.IsPrime]

private abbrev C := A ⧸ J
private abbrev Aₚ := Localization.AtPrime P
private abbrev Jₚ := J.map (algebraMap A (Aₚ P))
private abbrev F := Aₚ P ⧸ Jₚ P J

/-- The actual affine fibre prime is the image of the original prime in the quotient. -/
abbrev relativeFibreQuotientPrime : Ideal (C J) := P.map (Ideal.Quotient.mk J)

omit [P.IsPrime] in
private theorem fibrePrime_comap (hJP : J ≤ P) :
    (relativeFibreQuotientPrime P J).comap (Ideal.Quotient.mk J) = P := by
  rw [relativeFibreQuotientPrime, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr hJP]

private theorem fibrePrime_isPrime (hJP : J ≤ P) : (relativeFibreQuotientPrime P J).IsPrime := by
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  rwa [Ideal.mk_ker]

/-- The actual quotient of the original local curve is the localization of
its real affine fibre at the image of the original point. -/
theorem relativeFibreQuotient_isLocalization (hJP : J ≤ P) :
    letI : (relativeFibreQuotientPrime P J).IsPrime := fibrePrime_isPrime P J hJP
    IsLocalization (relativeFibreQuotientPrime P J).primeCompl (F P J) := by
  let Q := relativeFibreQuotientPrime P J
  let : Q.IsPrime := fibrePrime_isPrime P J hJP
  let M := Algebra.algebraMapSubmonoid (C J) P.primeCompl
  let H := C J ⊗[A] Aₚ P
  let : IsLocalization M H := inferInstanceAs
    (IsLocalization (Algebra.algebraMapSubmonoid (C J) P.primeCompl) (C J ⊗[A] Aₚ P))
  have hM : M = Q.primeCompl := by
    ext t
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective t
    change (∃ r, r ∉ P ∧ Ideal.Quotient.mk J r = Ideal.Quotient.mk J b) ↔ Ideal.Quotient.mk J b ∉ Q
    constructor
    · rintro ⟨a, ha, h⟩
      rw [← h]
      change a ∉ Q.comap (Ideal.Quotient.mk J)
      rwa [fibrePrime_comap P J hJP]
    · intro h
      refine ⟨b, ?_, rfl⟩
      change b ∉ Q.comap (Ideal.Quotient.mk J) at h
      rwa [fibrePrime_comap P J hJP] at h
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor (Aₚ P) J
  exact hM ▸ IsLocalization.isLocalization_of_algEquiv M e.symm

/-- The actual fibre quotient is identified with the usual local ring of the affine fibre. -/
def relativeFibreQuotientAtPrimeEquiv (hJP : J ≤ P) :
    letI : (relativeFibreQuotientPrime P J).IsPrime := fibrePrime_isPrime P J hJP
    Localization.AtPrime (relativeFibreQuotientPrime P J) ≃ₐ[C J] F P J := by
  letI := fibrePrime_isPrime P J hJP
  let := relativeFibreQuotient_isLocalization P J hJP
  exact IsLocalization.algEquiv (relativeFibreQuotientPrime P J).primeCompl _ _

end WP.AlgebraicGeometry
