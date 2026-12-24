import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Localization.Away.Basic

/-! Field-valued tests of a parameter algebra detect identities on the
actual constant affine curve charts, also after localization. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D A : Type} [Field K] [CommRing D] [Algebra K D] [CommRing A] [Algebra K A]

/-- Evaluation of the parameter coordinates in an actual constant chart. -/
def actualFieldTestTensorMap (p : D →ₐ[K] K) : D ⊗[K] A →ₐ[K] A :=
  Algebra.TensorProduct.productMap ((Algebra.ofId K A).comp p) (AlgHom.id K A)

private theorem fieldTestTensor_repr {ι : Type} (b : Module.Basis ι K A)
    (p : D →ₐ[K] K) (z : D ⊗[K] A) (i : ι) :
    b.repr (actualFieldTestTensorMap p z) i = p ((b.baseChange D).repr z i) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul x y =>
    have h : actualFieldTestTensorMap p (x ⊗ₜ[K] y) = p x • y := by
      rw [actualFieldTestTensorMap, Algebra.TensorProduct.productMap,
        Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply,
        Algebra.smul_def]
    rw [h, Module.Basis.baseChange_repr_tmul, map_smul, Finsupp.smul_apply]
    calc
      _ = b.repr y i • p x := mul_comm _ _
      _ = _ := (p.toLinearMap.map_smul _ _).symm

/-- A jointly zero-detecting family of original field points remains
jointly zero-detecting on a constant affine chart. -/
theorem actualFieldTestTensorMap_zero {ι : Type} (p : ι → D →ₐ[K] K)
    (h : ∀ d, (∀ i, p i d = 0) → d = 0) (z : D ⊗[K] A)
    (hz : ∀ i, actualFieldTestTensorMap (A := A) (p i) z = 0) : z = 0 := by
  let b := Module.Basis.ofVectorSpace K A
  apply (b.baseChange D).repr.injective
  rw [map_zero]
  ext j
  exact h _ fun i => by
    rw [← fieldTestTensor_repr b, hz, map_zero, Finsupp.zero_apply]

/-- Restriction of an actual field evaluation to a principal open of the
constant chart. The denominator is the literal evaluated function. -/
def actualFieldTestLocalizationMap (p : D →ₐ[K] K) (s : D ⊗[K] A) :
    Localization.Away s →+* Localization.Away (actualFieldTestTensorMap p s) :=
  IsLocalization.Away.map _ _ (actualFieldTestTensorMap p).toRingHom s

private theorem actualFieldTestLocalizationMap_algebraMap (p : D →ₐ[K] K)
    (s b : D ⊗[K] A) :
    actualFieldTestLocalizationMap p s (algebraMap _ (Localization.Away s) b) =
      algebraMap _ (Localization.Away (actualFieldTestTensorMap p s))
        (actualFieldTestTensorMap p b) := by
  unfold actualFieldTestLocalizationMap IsLocalization.Away.map
  exact IsLocalization.map_eq (M := Submonoid.powers s)
      (T := Submonoid.powers (actualFieldTestTensorMap p s))
      (g := (actualFieldTestTensorMap p).toRingHom) (S := Localization.Away s)
      (Q := Localization.Away (actualFieldTestTensorMap p s)) (by
        rintro x ⟨n, rfl⟩
        exact ⟨n, (map_pow (actualFieldTestTensorMap p).toRingHom s n).symm⟩) b

/-- On an integral actual constant affine chart, vanishing under all
field evaluations continues to detect zero after any principal localization. -/
theorem actualFieldTestLocalizationMap_zero [IsDomain A] {ι : Type}
    (p : ι → D →ₐ[K] K) (h : ∀ d, (∀ i, p i d = 0) → d = 0)
    (s : D ⊗[K] A) (z : Localization.Away s)
    (hz : ∀ i, actualFieldTestLocalizationMap (A := A) (p i) s z = 0) : z = 0 := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s z
  have hEval (i : ι) :
      algebraMap A (Localization.Away (actualFieldTestTensorMap (p i) s))
        (actualFieldTestTensorMap (p i) a) = 0 := by
    have hh := congrArg (actualFieldTestLocalizationMap (p i) s) ha
    rw [map_mul, hz, zero_mul, actualFieldTestLocalizationMap_algebraMap] at hh
    exact hh.symm
  have hMul (i : ι) : actualFieldTestTensorMap (p i) (a * s) = 0 := by
    let t := actualFieldTestTensorMap (p i) s
    by_cases ht : t = 0
    · rw [map_mul, show actualFieldTestTensorMap (p i) s = 0 from ht, mul_zero]
    · have hinj : Function.Injective (algebraMap A (Localization.Away t)) :=
        IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
      have ha₀ := hinj ((hEval i).trans (map_zero _).symm)
      rw [map_mul, ha₀, zero_mul]
  have hZero := actualFieldTestTensorMap_zero p h (a * s) hMul
  have hsUnit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s
  have hCoeff : algebraMap (D ⊗[K] A) (Localization.Away s) a = 0 := by
    apply hsUnit.mul_left_inj.mp
    rw [zero_mul, ← map_mul, hZero, map_zero]
  apply (hsUnit.pow n).mul_left_inj.mp
  rwa [zero_mul, ha]

end WP.AlgebraicGeometry.MarkedCurves
