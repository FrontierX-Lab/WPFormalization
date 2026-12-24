import Papers.WP.Proof.External.Classical.ActualCountableChartCoefficients

/-! Control of affine coordinates over the smaller field gives injectivity
of the scalar extension map. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {E A ι : Type} [Field E] [CommRing A] [Algebra E A]

variable {K : Subfield E} {S : Subalgebra K A}

/-- Extend the smaller coordinate algebra inside the original one. -/
def chartMap (S : Subalgebra K A) : E ⊗[K] S →ₐ[E] A :=
  Algebra.TensorProduct.lift (Algebra.ofId E A) S.val fun _ _ => Commute.all _ _

theorem chartMap_tmul (r : E) (x : S) : chartMap S (r ⊗ₜ[K] x) = r • (x : A) := by
  rw [chartMap, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
  rfl

/-- Applying an arbitrary linear functional to a scalar coordinate commutes
with taking the corresponding contraction of a tensor. -/
theorem chartMap_contraction (b : Module.Basis ι E A)
    (hb : ∀ x ∈ S, ∀ i, b.repr x i ∈ K) (l : E →ₗ[K] K) (i : ι) (z : E ⊗[K] S) :
    (l (b.coord i (chartMap S z)) : E) =
      b.coord i (contraction l (Algebra.TensorProduct.comm K E S z) : S) := by
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    let u : K := ⟨b.coord i x, hb x x.property i⟩
    rw [chartMap_tmul, map_smul, smul_eq_mul, mul_comm,
      show b.coord i x * r = u • r from rfl, map_smul,
      Algebra.TensorProduct.comm_tmul, contraction_tmul]
    change (u : E) * (l r : E) = b.coord i ((l r : E) • (x : A))
    rw [map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq =>
    simp only [map_add, Subalgebra.coe_add, Subfield.coe_add, hp, hq]

theorem chartMap_injective (b : Module.Basis ι E A)
    (hb : ∀ x ∈ S, ∀ i, b.repr x i ∈ K) : Function.Injective (chartMap S) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hn
  let e := Algebra.TensorProduct.comm K E S
  obtain ⟨l, hl⟩ := exists_contraction_ne_zero ((map_ne_zero_iff e e.injective).mpr hn)
  apply hl
  apply Subtype.ext
  apply b.ext_elem_iff.mpr
  intro i
  have he := chartMap_contraction b hb l i z
  rw [hz, map_zero, map_zero] at he
  simpa [Module.Basis.coord_apply, e] using he.symm

end WP.NefFoundations.Hyperplane
