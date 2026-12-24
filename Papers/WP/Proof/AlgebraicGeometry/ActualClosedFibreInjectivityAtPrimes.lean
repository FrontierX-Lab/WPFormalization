import Papers.WP.Proof.AlgebraicGeometry.ActualClosedFibreInjectivityPowers
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.BaseChange

/-! Extending closed-fibre injectivity to residue fields via separated cycles. -/

noncomputable section
set_option autoImplicit false

open TensorProduct
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry

variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] (d : M →ₗ[R] N)

/-- Injectivity after reduction by a prime gives injectivity over its residue field. -/
theorem actualInjective_residue_of_injective_primeQuotient
    (q : Ideal R) [q.IsPrime] (h : Function.Injective (d.lTensor (R ⧸ q))) :
    Function.Injective (d.lTensor q.ResidueField) := by
  let D := R ⧸ q
  let K := q.ResidueField
  let eM := AlgebraTensorModule.cancelBaseChange R D K K M
  let eN := AlgebraTensorModule.cancelBaseChange R D K K N
  have comm (z : K ⊗[D] (D ⊗[R] M)) :
      d.lTensor K (eM z) = eN ((d.baseChange D).lTensor K z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      induction x using TensorProduct.inductionOn with
      | tmul => rfl
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  have : Module.Flat D K := IsLocalization.flat K D⁰
  have hK := Module.Flat.lTensor_preserves_injective_linearMap (M := K) (d.baseChange D) h
  intro z w hzw
  apply eM.symm.injective
  apply hK
  apply eN.injective
  simpa only [← comm, LinearEquiv.apply_symm_apply] using hzw

variable [IsNoetherianRing R] [Module.Flat R N] (m : Ideal R) [m.IsMaximal]

/-- A degree-zero cycle after quotienting the base by `q` lies in every power of `m`
if the degree-zero differential is injective on the closed fibre. -/
theorem actualClosedFibreCycle_mem_quotient_power
    (h : Function.Injective (d.lTensor (R ⧸ m))) (q : Ideal R)
    (z : (R ⧸ q) ⊗[R] M) (hz : d.lTensor (R ⧸ q) z = 0) (n : ℕ) :
    z ∈ m ^ n • (⊤ : Submodule R ((R ⧸ q) ⊗[R] M)) := by
  let u := TensorProduct.mk R (R ⧸ q) M 1
  have hu : Function.Surjective u := by
    intro v
    let e := quotTensorEquivQuotSMul M q
    obtain ⟨x, hx⟩ := (q • (⊤ : Submodule R M)).mkQ_surjective (e v)
    refine ⟨x, e.injective ?_⟩
    exact (quotTensorEquivQuotSMul_mk_one_tmul q x).trans hx
  obtain ⟨x, rfl⟩ := hu z
  have hx : d x ∈ q • (⊤ : Submodule R N) := by
    rw [← LinearMap.ker_tensorProductMk N (I := q)]
    exact hz
  change x ∈ Submodule.comap u (m ^ n • ⊤)
  have hker : LinearMap.ker u = q • (⊤ : Submodule R M) :=
    LinearMap.ker_tensorProductMk M
  rw [Submodule.comap_smul_top_of_surjective _ u hu, hker, ← Submodule.sup_smul]
  exact actualClosedFibreInjective_mem_smul_of_map_mem d m h n (m ^ n ⊔ q) le_sup_left x
    (Submodule.smul_mono_left le_sup_right hx)

/-- To propagate closed-fibre injectivity it suffices that cycles over the given prime
quotient are separated. Neither cochain term is assumed finite over the base. -/
theorem actualClosedFibreInjective_residue_of_separatedCycles
    (h : Function.Injective (d.lTensor (R ⧸ m))) (q : Ideal R) [q.IsPrime]
    (hsep : ∀ z : (R ⧸ q) ⊗[R] M, d.lTensor (R ⧸ q) z = 0 →
      (∀ n : ℕ, z ∈ m ^ n • (⊤ : Submodule R ((R ⧸ q) ⊗[R] M))) → z = 0) :
    Function.Injective (d.lTensor q.ResidueField) := by
  apply actualInjective_residue_of_injective_primeQuotient d q
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  exact hsep z hz (actualClosedFibreCycle_mem_quotient_power d m h q z hz)

end WP.AlgebraicGeometry
