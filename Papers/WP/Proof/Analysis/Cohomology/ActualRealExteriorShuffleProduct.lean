import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.Algebra.Algebra.Bilinear

/-! Compatibility of the actual exterior algebra of real covectors with the
shuffle product on real alternating forms in all degrees. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace WP.Geometry.Cohomology

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The original determinant pairing, read as an alternating form. -/
def actualRealExteriorRead (n : ℕ) :
    (⋀[ℝ]^n (Module.Dual ℝ E)) →ₗ[ℝ] (E [⋀^Fin n]→ₗ[ℝ] ℝ) :=
  exteriorPower.alternatingMapLinearEquiv.symm.toLinearMap.comp (exteriorPower.pairingDual ℝ E n)

/-- The pinned shuffle product using the actual real multiplication on tensor coefficients. -/
def actualRealExteriorShuffleProduct (p q : ℕ) :
    (E [⋀^Fin p]→ₗ[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin q]→ₗ[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin (p + q)]→ₗ[ℝ] ℝ) :=
  TensorProduct.curry ((AlternatingMap.domDomCongrₗ ℝ finSumFinEquiv).toLinearMap.comp
    ((LinearMap.compAlternatingMapₗ ℝ (LinearMap.mul' ℝ ℝ)).comp AlternatingMap.domCoprod'))

theorem actualRealExteriorShuffleProduct_apply {p q : ℕ}
    (a : E [⋀^Fin p]→ₗ[ℝ] ℝ) (b : E [⋀^Fin q]→ₗ[ℝ] ℝ) :
    actualRealExteriorShuffleProduct p q a b =
      ((LinearMap.mul' ℝ ℝ).compAlternatingMap (a.domCoprod b)).domDomCongr finSumFinEquiv :=
  rfl

private def covectorProduct {ι : Type} [Fintype ι] (a : ι → Module.Dual ℝ E) :
    MultilinearMap ℝ (fun _ : ι => E) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ ι ℝ).compLinearMap a

private theorem covectorProduct_alt_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → Module.Dual ℝ E) (v : ι → E) :
    (covectorProduct a).alternatization v = (Matrix.of (fun i j => a j (v i))).det := by
  simp only [Matrix.det_apply, Matrix.of_apply, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, covectorProduct, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

private theorem exteriorRead_generators {n : ℕ} (a : Fin n → Module.Dual ℝ E) :
    actualRealExteriorRead n (exteriorPower.ιMulti ℝ n a) =
      (covectorProduct a).alternatization := by
  apply AlternatingMap.ext
  intro v
  rw [covectorProduct_alt_apply]
  change exteriorPower.alternatingMapLinearEquiv.symm
    (exteriorPower.pairingDual ℝ E n (exteriorPower.ιMulti ℝ n a)) v = _
  rw [exteriorPower.alternatingMapLinearEquiv_symm_apply]
  exact exteriorPower.pairingDual_ιMulti_ιMulti a v

private theorem covectorProduct_sum {p q : ℕ}
    (a : Fin p → Module.Dual ℝ E) (b : Fin q → Module.Dual ℝ E) :
    (LinearMap.mul' ℝ ℝ).compMultilinearMap
      ((covectorProduct a).domCoprod (covectorProduct b)) = covectorProduct (Sum.elim a b) := by
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply,
    LinearMap.mul'_apply, covectorProduct, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

set_option maxHeartbeats 850000 in
-- Elaborate the original tensor-multiplication and the standard sum-index reindexing.
private theorem exteriorShuffle_generators {p q : ℕ}
    (a : Fin p → Module.Dual ℝ E) (b : Fin q → Module.Dual ℝ E) :
    actualRealExteriorShuffleProduct p q
      (actualRealExteriorRead p (exteriorPower.ιMulti ℝ p a))
      (actualRealExteriorRead q (exteriorPower.ιMulti ℝ q b)) =
        actualRealExteriorRead (p + q) (exteriorPower.ιMulti ℝ (p + q) (Fin.append a b)) := by
  rw [exteriorRead_generators, exteriorRead_generators, exteriorRead_generators,
    actualRealExteriorShuffleProduct_apply, ← MultilinearMap.domCoprod_alternization,
    ← LinearMap.compMultilinearMap_alternatization, covectorProduct_sum]
  apply AlternatingMap.ext
  intro v
  change (covectorProduct (Sum.elim a b)).alternatization (v ∘ finSumFinEquiv) = _
  rw [covectorProduct_alt_apply, covectorProduct_alt_apply]
  let A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
    Matrix.of (fun i j => Fin.append a b j (v i))
  have hSub : Matrix.of (fun i j => (Sum.elim a b) j ((v ∘ finSumFinEquiv) i)) =
      A.submatrix finSumFinEquiv finSumFinEquiv := by
    ext i j
    cases j <;> simp [A, Fin.append_left, Fin.append_right]
  rw [hSub]
  exact Matrix.det_submatrix_equiv_self finSumFinEquiv A

set_option maxHeartbeats 900000 in
-- Extend the generator identity along both finite linear combinations of exterior generators.
/-- In every bidegree, the actual internal exterior multiplication of real covectors
becomes the pinned shuffle product on the original real alternating forms. -/
theorem actualRealExteriorRead_product {p q : ℕ}
    (x : ⋀[ℝ]^p (Module.Dual ℝ E)) (y : ⋀[ℝ]^q (Module.Dual ℝ E)) :
    actualRealExteriorShuffleProduct p q (actualRealExteriorRead p x) (actualRealExteriorRead q y) =
      actualRealExteriorRead (p + q)
        (DirectSum.gMulLHom ℝ (fun n : ℕ => ⋀[ℝ]^n (Module.Dual ℝ E)) x y) := by
  have hx : x ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ p)) := by
    simp only [exteriorPower.ιMulti_span, Submodule.mem_top]
  have hy : y ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ q)) := by
    simp only [exteriorPower.ιMulti_span, Submodule.mem_top]
  induction hx, hy using Submodule.span_induction₂
  case mem_mem x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    have h := exteriorShuffle_generators a b
    rw [h]
    apply congrArg (actualRealExteriorRead (E := E) (p + q))
    apply Subtype.ext
    exact (ExteriorAlgebra.ιMulti_mul_ιMulti a b).symm
  all_goals simp_all only [map_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply]

end WP.Geometry.Cohomology
