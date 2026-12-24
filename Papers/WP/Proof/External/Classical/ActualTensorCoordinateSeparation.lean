import Papers.WP.Proof.External.Classical.ActualIndependentCoordinatePair

/-! A nonzero tensor stays nonzero when the first coordinate is specialized
outside one principal closed set. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace WP.NefFoundations.Hyperplane

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

variable {B : Type} [CommRing B] [Algebra K B]

/-- Contract the second component against a linear functional. -/
def contraction (l : B →ₗ[K] K) : A ⊗[K] B →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap.comp (LinearMap.lTensor A l)

theorem contraction_tmul (l : B →ₗ[K] K) (a : A) (b : B) :
    contraction l (a ⊗ₜ[K] b) = l b • a := by
  simp [contraction]

/-- Nonvanishing of a tensor can be witnessed by one scalar-valued coordinate
of its second factor. -/
theorem exists_contraction_ne_zero {z : A ⊗[K] B} (hz : z ≠ 0) :
    ∃ l : B →ₗ[K] K, contraction l z ≠ 0 := by
  let e := Module.Free.chooseBasis K A
  let f := Module.Free.chooseBasis K B
  by_contra! h
  apply hz
  apply (e.tensorProduct f).repr.injective
  ext ⟨i, j⟩
  have he : (e.tensorProduct f).repr z (i, j) =
      e.coord i (contraction (f.coord j) z) := by
    clear h hz
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply, contraction_tmul, map_smul]
      simp [Module.Basis.coord_apply]
    | add x y hx hy => simp [hx, hy]
  rw [he, h]
  simp

/-- A rational point of the first factor specializes the tensor algebra. -/
def specialize (s : A →ₐ[K] K) : A ⊗[K] B →ₐ[K] B :=
  (Algebra.TensorProduct.lid K B).toAlgHom.comp
    (Algebra.TensorProduct.map s (AlgHom.id K B))

theorem contraction_specialize (s : A →ₐ[K] K) (l : B →ₗ[K] K) (z : A ⊗[K] B) :
    s (contraction l z) = l (specialize s z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [contraction_tmul, specialize, map_smul, mul_comm]
  | add x y hx hy => simp [hx, hy]

end WP.NefFoundations.Hyperplane
