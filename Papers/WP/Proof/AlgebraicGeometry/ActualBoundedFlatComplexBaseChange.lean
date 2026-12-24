import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedFlatComplexTensorExact
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Base change of quasi-isomorphisms between actual bounded flat cochain complexes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S]

private theorem flat_prod (M N : Type) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Flat R M] [Module.Flat R N] :
    Module.Flat R (M × N) := by
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro U V _ _ _ _ f hf
  have hM := Module.Flat.lTensor_preserves_injective_linearMap (M := M) f hf
  have hN := Module.Flat.lTensor_preserves_injective_linearMap (M := N) f hf
  let eU := TensorProduct.prodLeft R R M N U
  let eV := TensorProduct.prodLeft R R M N V
  have hComp : eV.toLinearMap.comp (f.lTensor (M × N)) =
      (LinearMap.prodMap (f.lTensor M) (f.lTensor N)).comp eU.toLinearMap := by
    ext <;> simp [eU, eV, TensorProduct.prodLeft_tmul]
  intro x y hxy
  have hxy' := congrArg eV hxy
  change (eV.toLinearMap.comp (f.lTensor (M × N))) x =
    (eV.toLinearMap.comp (f.lTensor (M × N))) y at hxy'
  rw [hComp] at hxy'
  exact eU.injective (Prod.ext (hM (congrArg Prod.fst hxy')) (hN (congrArg Prod.snd hxy')))

private theorem complex_exactAt_iff (C : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ) :
    C.ExactAt (n + 1) ↔
      Function.Exact (C.d n (n + 1)).hom (C.d (n + 1) (n + 1 + 1)).hom := by
  rw [C.exactAt_iff' n (n + 1) (n + 1 + 1)
    (ComplexShape.prev_eq' _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl))
    (ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) from rfl))]
  exact ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (C.sc' n (n + 1) (n + 1 + 1))

private theorem quasiIso_iff_cone_acyclic
    {P C : CochainComplex (ModuleCat.{0} R) ℤ} (f : P ⟶ C) :
    QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
    ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact (HomotopyCategory.subcategoryAcyclic (ModuleCat R)).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)

set_option maxHeartbeats 1200000 in
-- The cone and scalar-extension comparison involves the abelian module-category instances.
/-- Ordinary scalar extension along any ring map preserves an actual quasi-isomorphism
between two bounded-above termwise flat complexes. -/
theorem actualBoundedFlatComplex_baseChange_quasiIso
    (φ : R →+* S) {P C : CochainComplex (ModuleCat.{0} R) ℤ} (f : P ⟶ C)
    [QuasiIso f] (N : ℤ)
    (hPBound : ∀ n, N ≤ n → Subsingleton (P.X n))
    (hCBound : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hPFlat : ∀ n, Module.Flat R (P.X n))
    (hCFlat : ∀ n, Module.Flat R (C.X n)) :
    QuasiIso (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  let K := CochainComplex.mappingCone f
  let F := ModuleCat.extendScalars φ
  let T := (ModuleCat.restrictScalars φ).obj (ModuleCat.of S S)
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let : F.Additive := F.additive_of_preservesBinaryBiproducts
  have hKBound (n : ℤ) (hn : N ≤ n) : Subsingleton (K.X n) := by
    apply ModuleCat.isZero_iff_subsingleton.mp
    exact (CochainComplex.mappingCone.isZero_X_iff f n).mpr
      ⟨ModuleCat.isZero_iff_subsingleton.mpr (hPBound (n + 1) (by omega)),
        ModuleCat.isZero_iff_subsingleton.mpr (hCBound n hn)⟩
  have hKFlat (n : ℤ) : Module.Flat R (K.X n) := by
    let : Module.Flat R (P.X (n + 1)) := hPFlat (n + 1)
    let : Module.Flat R (C.X n) := hCFlat n
    let : Module.Flat R (P.X (n + 1) × C.X n) := flat_prod _ _
    exact Module.Flat.of_linearEquiv
      ((HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl) ≪≫
        ModuleCat.biprodIsoProd (P.X (n + 1)) (C.X n)).toLinearEquiv
  have hKA : K.Acyclic := (quasiIso_iff_cone_acyclic f).mp inferInstance
  have hKExact (n : ℤ) := (complex_exactAt_iff K n).mp (hKA (n + 1))
  apply (quasiIso_iff_cone_acyclic _).mpr
  intro j
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso f F
  apply (exactAt_iff_of_quasiIsoAt e.hom j).mp
  let n := j - 1
  have hj : n + 1 = j := by dsimp [n]; omega
  rw [← hj]
  apply (complex_exactAt_iff ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n).mpr
  exact actualBoundedFlatComplex_lTensor_exact K T N hKBound hKFlat hKExact n

end WP.AlgebraicGeometry
