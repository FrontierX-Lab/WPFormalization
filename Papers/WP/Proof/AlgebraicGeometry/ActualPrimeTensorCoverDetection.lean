import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! A jointly surjective affine family detects sections after a prime specialization
when the specialized target is reduced. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private theorem tensor_one_zero_iff (p : Ideal R) (x : A) :
    (1 : R ⧸ p) ⊗ₜ[R] x = 0 ↔ x ∈ p.map (algebraMap R A) := by
  rw [← (quotTensorEquivQuotSMul A p).injective.eq_iff,
    quotTensorEquivQuotSMul_mk_one_tmul, map_zero, Submodule.Quotient.mk_eq_zero,
    Ideal.smul_top_eq_map]
  rfl

set_option maxHeartbeats 1200000 in
-- Compare the kernel in the tensor quotient with each prime in the covering.
/-- Joint surjectivity on spectra detects elements of the tensor product with
a prime quotient. Nilpotents in the original rings are allowed. -/
theorem actualPrimeTensorCover_detection {ι : Type} {B : ι → Type}
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] (f : ∀ i, A →ₐ[R] B i)
    (cover : ∀ q : PrimeSpectrum A, ∃ i, ∃ z : PrimeSpectrum (B i),
      Ideal.comap (f i).toRingHom z.asIdeal = q.asIdeal)
    (p : Ideal R) (hred : IsReduced (A ⧸ p.map (algebraMap R A)))
    (x : (R ⧸ p) ⊗[R] A)
    (hx : ∀ i, (f i).toLinearMap.lTensor (R ⧸ p) x = 0) : x = 0 := by
  obtain ⟨a, ha⟩ := TensorProduct.mk_surjective R A (R ⧸ p) Ideal.Quotient.mk_surjective x
  change (1 : R ⧸ p) ⊗ₜ[R] a = x at ha
  subst x
  apply (tensor_one_zero_iff p a).mpr
  have hrad := (Ideal.isRadical_iff_quotient_reduced _).mpr hred
  rw [← hrad.radical, Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro q hq
  obtain ⟨i, z, hz⟩ := cover ⟨q, hq.2⟩
  have he : Ideal.comap (f i).toRingHom z.asIdeal = q :=
    hz
  have hle : p.map (algebraMap R (B i)) ≤ z.asIdeal := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change algebraMap R (B i) r ∈ z.asIdeal
    rw [← (f i).commutes]
    change algebraMap R A r ∈ Ideal.comap (f i).toRingHom z.asIdeal
    rw [he]
    exact hq.1 (Ideal.mem_map_of_mem _ hr)
  rw [← he]
  apply hle
  apply (tensor_one_zero_iff p (f i a)).mp
  exact hx i

end WP.AlgebraicGeometry
