import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.FiniteType

/-! Closed equations on a coefficient algebra with values in the
different free modules of homogeneous sections. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R C T : Type} [CommRing R] [CommRing C] [Algebra R C]
    [CommRing T] [Algebra R T]

private theorem repr_image {V ι : Type} [AddCommGroup V] [Module R V]
    (b : Module.Basis ι R V) (f : C →ₐ[R] T) (z : C ⊗[R] V) (i : ι) :
    (b.baseChange T).repr (TensorProduct.map f.toLinearMap LinearMap.id z) i =
      f ((b.baseChange C).repr z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul c v =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, map_smul]
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]

variable {I : Type} {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    {ι : I → Type} (b : ∀ i, Module.Basis (ι i) R (V i))
    (z : ∀ i, C ⊗[R] V i)

/-- All coefficients of the given universal sections, in their respective bases. -/
def actualPowerSectionIdeal : Ideal C :=
  Ideal.span (Set.range fun a : Σ i, ι i => ((b a.1).baseChange C).repr (z a.1) a.2)

/-- The equations cut out exactly simultaneous vanishing after scalar extension.
The test algebra need not be flat over either ring. -/
theorem actualPowerSectionIdeal_le_ker_iff (f : C →ₐ[R] T) :
    actualPowerSectionIdeal b z ≤ RingHom.ker f.toRingHom ↔
      ∀ i, TensorProduct.map f.toLinearMap LinearMap.id (z i) = 0 := by
  rw [actualPowerSectionIdeal, Ideal.span_le]
  constructor
  · intro h i
    apply ((b i).baseChange T).repr.injective
    ext j
    rw [repr_image, map_zero, Finsupp.zero_apply]
    exact h (Set.mem_range_self (⟨i, j⟩ : Σ i, ι i))
  · rintro h _ ⟨⟨i, j⟩, rfl⟩
    change f (((b i).baseChange C).repr (z i) j) = 0
    rw [← repr_image, h, map_zero, Finsupp.zero_apply]

/-- The closed solution algebra represents simultaneous vanishing on every test ring. -/
def actualPowerSectionSolutions :
    ((C ⧸ actualPowerSectionIdeal b z) →ₐ[R] T) ≃
      {f : C →ₐ[R] T // ∀ i, TensorProduct.map f.toLinearMap LinearMap.id (z i) = 0} where
  toFun a := by
    let p := Ideal.Quotient.mkₐ R (actualPowerSectionIdeal b z)
    refine ⟨a.comp p, (actualPowerSectionIdeal_le_ker_iff b z _).mp ?_⟩
    intro x hx
    change a (p x) = 0
    have h : p x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [h, map_zero]
  invFun f := Ideal.Quotient.liftₐ _ f.val
    (fun _ hx => RingHom.mem_ker.mp
      ((actualPowerSectionIdeal_le_ker_iff b z f.val).mpr f.property hx))
  left_inv a := by
    apply Ideal.Quotient.algHom_ext R
    apply AlgHom.ext
    intro x
    rfl
  right_inv f := Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _)

/-- The solution algebra remains finite type even with equations indexed by
all homogeneous degrees. -/
theorem actualPowerSectionSolutions_finiteType [Algebra.FiniteType R C] :
    Algebra.FiniteType R (C ⧸ actualPowerSectionIdeal b z) := by
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
