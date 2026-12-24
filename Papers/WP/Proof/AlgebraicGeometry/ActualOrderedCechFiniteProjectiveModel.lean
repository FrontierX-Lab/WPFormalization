import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveIntCechModel
import Mathlib.Algebra.Homology.Embedding.Extend

/-! Transfer from an integer-graded perfect model to the actual ordered complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R]

private abbrev e := ComplexShape.embeddingUpNat

private abbrev eTerm (C : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    ((C.extend e).X (n : ℤ)) ≃ₗ[R] C.X n :=
  (C.extendXIso e (show e.f n = (n : ℤ) from rfl)).toLinearEquiv

private theorem eDiff (C : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    ((C.extend e).d (n : ℤ) ((n : ℤ) + 1)).hom =
      ((eTerm C (n + 1)).symm.toLinearMap.comp (C.d n (n + 1)).hom).comp
        (eTerm C n).toLinearMap := by
  have h := C.extend_d_eq e (show e.f n = (n : ℤ) from rfl)
    (show e.f (n + 1) = (n : ℤ) + 1 from rfl)
  exact congrArg ModuleCat.Hom.hom h

private theorem exact_conj_iff {A' B' C' A B C : Type}
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A'] [Module R B'] [Module R C'] [Module R A] [Module R B] [Module R C]
    (a : A' ≃ₗ[R] A) (b : B' ≃ₗ[R] B) (c : C' ≃ₗ[R] C)
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    Function.Exact ((b.symm.toLinearMap.comp f).comp a.toLinearMap)
      ((c.symm.toLinearMap.comp g).comp b.toLinearMap) ↔ Function.Exact f g := by
  rw [LinearEquiv.precomp_exact_iff_exact, LinearMap.comp_assoc,
    LinearEquiv.postcomp_exact_iff_exact, LinearEquiv.conj_symm_exact_iff_exact]

private theorem extend_exact_iff (C : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    Function.Exact ((C.extend e).d (n : ℤ) ((n : ℤ) + 1)).hom
      ((C.extend e).d ((n : ℤ) + 1) ((n : ℤ) + 1 + 1)).hom ↔
      Function.Exact (C.d n (n + 1)).hom (C.d (n + 1) (n + 1 + 1)).hom := by
  change Function.Exact ((C.extend e).d (n : ℤ) ((n : ℤ) + 1)).hom
    ((C.extend e).d ((n + 1 : ℕ) : ℤ) (((n + 1 : ℕ) : ℤ) + 1)).hom ↔ _
  rw [eDiff C n, eDiff C (n + 1)]
  exact exact_conj_iff _ _ _ _ _

private theorem extend_lTensor_exact_iff (C : CochainComplex (ModuleCat.{0} R) ℕ)
    (T : Type) [AddCommGroup T] [Module R T] (n : ℕ) :
    Function.Exact (((C.extend e).d (n : ℤ) ((n : ℤ) + 1)).hom.lTensor T)
      (((C.extend e).d ((n : ℤ) + 1) ((n : ℤ) + 1 + 1)).hom.lTensor T) ↔
      Function.Exact ((C.d n (n + 1)).hom.lTensor T)
        ((C.d (n + 1) (n + 1 + 1)).hom.lTensor T) := by
  change Function.Exact (((C.extend e).d (n : ℤ) ((n : ℤ) + 1)).hom.lTensor T)
    (((C.extend e).d ((n + 1 : ℕ) : ℤ) (((n + 1 : ℕ) : ℤ) + 1)).hom.lTensor T) ↔ _
  rw [eDiff C n, eDiff C (n + 1)]
  simp only [LinearMap.lTensor_comp]
  exact exact_conj_iff ((eTerm C n).lTensor T) ((eTerm C (n + 1)).lTensor T)
    ((eTerm C (n + 1 + 1)).lTensor T) _ _

set_option maxHeartbeats 950000 in
-- The original bounded flat complex and its extension have different coefficient types.
/-- The actual ordered complex over a local base is positively exact when
its original residue complex is positively exact and it admits a bounded
finite-projective model after extension by zero to integer degrees. -/
theorem actualOrderedCech_positiveExact_of_finiteProjectiveModel [IsLocalRing R]
    (C : CochainComplex (ModuleCat.{0} R) ℕ) {P : CochainComplex (ModuleCat.{0} R) ℤ}
    (f : P ⟶ C.extend e) [QuasiIso f]
    (N : ℕ) (hPBound : ∀ n : ℤ, (N : ℤ) ≤ n → Subsingleton (P.X n))
    (hCBound : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hPFinite : ∀ n, Module.Finite R (P.X n))
    (hPProjective : ∀ n, Module.Projective R (P.X n))
    (hCFlat : ∀ n, Module.Flat R (C.X n))
    (hFibre : ∀ n, Function.Exact ((C.d n (n + 1)).hom.lTensor (IsLocalRing.ResidueField R))
      ((C.d (n + 1) (n + 1 + 1)).hom.lTensor (IsLocalRing.ResidueField R))) :
    ∀ n, Function.Exact (C.d n (n + 1)).hom (C.d (n + 1) (n + 1 + 1)).hom := by
  let D := C.extend e
  have hDBound (n : ℤ) (hn : (N : ℤ) ≤ n) : Subsingleton (D.X n) := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ℤ) = n := ⟨n.toNat, by omega⟩
    let : Subsingleton (C.X j) := hCBound j (by omega)
    exact (eTerm C j).injective.subsingleton
  have hDFlat (n : ℤ) : Module.Flat R (D.X n) := by
    by_cases hn : 0 ≤ n
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ℤ) = n := ⟨n.toNat, by omega⟩
      let : Module.Flat R (C.X j) := hCFlat j
      exact Module.Flat.of_linearEquiv (eTerm C j)
    · have hZ : IsZero (D.X n) := C.isZero_extend_X e n (fun j h => by
        change (j : ℤ) = n at h
        omega)
      let : Subsingleton (D.X n) := ModuleCat.isZero_iff_subsingleton.mp hZ
      let : Module.Free R (D.X n) := Module.Free.of_subsingleton R _
      exact Module.Flat.of_free
  have h := actualFiniteProjectiveIntCechModel_positiveExact_of_residue f N hPBound hDBound
    hPFinite hPProjective hDFlat
    (fun n => (extend_lTensor_exact_iff C (IsLocalRing.ResidueField R) n).mpr (hFibre n))
  exact fun n => (extend_exact_iff C n).mp (h n)

end WP.AlgebraicGeometry
