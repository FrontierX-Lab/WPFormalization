import Papers.WP.Proof.AlgebraicGeometry.ActualStandardChartCoefficientDescent
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange

/-! Finite coefficient models of the literal affine nodal quotient and
its actual étale affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial TensorProduct
open scoped Polynomial.Bivariate
open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeTensor

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem nodeBasis_eq_pow (A : Type) [CommRing A] (a : A) (d : ℤ) :
    NodeLaurent.nodeBasis A a d =
      (Ideal.Quotient.mk (equationIdeal A a) (innerX A)) ^ d.toNat *
      (Ideal.Quotient.mk (equationIdeal A a) (outerY A)) ^ (-d).toNat := by
  rw [NodeLaurent.nodeBasis_apply, ← map_pow, ← map_pow, ← map_mul]
  congr 1
  rw [axisMonomial, innerX, outerY, ← map_pow, C_mul_X_pow_eq_monomial, X_pow_eq_monomial]

private theorem coordinateChangeAt_basis {B A : Type} [CommRing B] [CommRing A]
    (f : B →+* A) (a : B) (b : A) (h : f a = b) (d : ℤ) :
    coefficientChangeAt f a b h (NodeLaurent.nodeBasis B a d) =
      NodeLaurent.nodeBasis A b d := by
  rw [nodeBasis_eq_pow, nodeBasis_eq_pow, map_mul, map_pow, map_pow,
    coefficientChangeAt_x, coefficientChangeAt_y]

private theorem coordinateChangeAt_repr {B A : Type} [CommRing B] [CommRing A]
    (f : B →+* A) (a : B) (b : A) (h : f a = b) (z : CoordinateRing B a) (d : ℤ) :
    (NodeLaurent.nodeBasis A b).repr (coefficientChangeAt f a b h z) d =
      f ((NodeLaurent.nodeBasis B a).repr z d) := by
  classical
  let B₀ := NodeLaurent.nodeBasis B a
  let B₁ := NodeLaurent.nodeBasis A b
  let c := B₀.repr z
  have hSum : coefficientChangeAt f a b h z =
      ∑ i ∈ c.support, f (c i) • B₁ i := by
    calc
      _ = coefficientChangeAt f a b h (c.sum (fun i c ↦ c • B₀ i)) :=
        congrArg (coefficientChangeAt f a b h) (B₀.linearCombination_repr z).symm
      _ = _ := by
        rw [Finsupp.sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.smul_def, Algebra.smul_def, ← coefficientHom_eq_algebraMap a,
          ← coefficientHom_eq_algebraMap b, map_mul, coefficientChangeAt_coeff,
          coordinateChangeAt_basis]
  change B₁.repr (coefficientChangeAt f a b h z) d = f (c d)
  rw [hSum, map_sum, Finsupp.finsetSum_apply]
  calc
    _ = ∑ i ∈ c.support, if i = d then f (c i) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single',
        mul_one, Finsupp.single_apply]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      by_cases hd : d ∈ c.support
      · simp [hd]
      · have hc : c d = 0 := Finsupp.notMem_support_iff.mp hd
        simp [hd, hc]

private theorem coordinateChangeAt_injective {B A : Type} [CommRing B] [CommRing A]
    (f : B →+* A) (hf : Function.Injective f) (a : B) (b : A) (hab : f a = b) :
    Function.Injective (coefficientChangeAt f a b hab) := by
  intro x y hxy
  apply (NodeLaurent.nodeBasis B a).repr.injective
  ext d
  apply hf
  rw [← coordinateChangeAt_repr f a b hab, ← coordinateChangeAt_repr f a b hab, hxy]

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
  {I : Type} (C : I → Subalgebra K A) (a : A)

set_option maxHeartbeats 750000 in
-- The scalar actions pass through both polynomial layers and the nodal quotient.
/-- The literal node ring at the indicated coefficient stage maps into
the original node ring, preserving the parameter and both coordinates. -/
def actualNodalChartCoefficientMap (i : {i : I // a ∈ C i}) :
    CoordinateRing (C i.1) (⟨a, i.2⟩ : C i.1) →ₐ[K] CoordinateRing A a where
  toRingHom := coefficientChangeAt (C i.1).val.toRingHom ⟨a, i.2⟩ a rfl
  commutes' k :=
    (coefficientChangeAt_coeff (C i.1).val.toRingHom ⟨a, i.2⟩ a rfl
      (algebraMap K (C i.1) k)).trans (congrArg (coefficientHom a) ((C i.1).val.commutes k))

/-- The coefficient model embeds as its actual subalgebra of the original
node quotient, without domain assumptions on either ground ring. -/
def actualNodalChartCoefficientRangeIso (i : {i : I // a ∈ C i}) :
    CoordinateRing (C i.1) (⟨a, i.2⟩ : C i.1) ≃ₐ[K] (actualNodalChartCoefficientMap C a i).range :=
  AlgEquiv.ofInjective (actualNodalChartCoefficientMap C a i)
    (coordinateChangeAt_injective (C i.1).val.toRingHom Subtype.val_injective
      ⟨a, i.2⟩ a rfl)

/-- A finite subset of the literal original node quotient is contained
in a single original nodal coefficient stage once the same holds for
the original ground ring. -/
theorem actualNodalChartCoefficientRange_covers
    (hCover : ∀ s : Finset A, ∃ i, ∀ a ∈ s, a ∈ C i)
    (s : Finset (CoordinateRing A a)) :
    ∃ i : {i : I // a ∈ C i}, ∀ z ∈ s, z ∈ (actualNodalChartCoefficientMap C a i).range := by
  classical
  let B := NodeLaurent.nodeBasis A a
  let coeffs (z : CoordinateRing A a) := (B.repr z).support.image (B.repr z)
  obtain ⟨i, hi⟩ := hCover (insert a (s.biUnion coeffs))
  let j : {i : I // a ∈ C i} := ⟨i, hi a (Finset.mem_insert_self _ _)⟩
  refine ⟨j, fun z hz ↦ ?_⟩
  let c (d : ℤ) (hd : d ∈ (B.repr z).support) : C i :=
    ⟨B.repr z d, hi _ (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩))⟩
  let a₀ : C i := ⟨a, j.2⟩
  let B₀ := NodeLaurent.nodeBasis (C i) a₀
  refine ⟨(B.repr z).support.attach.sum (fun d ↦ c d.1 d.2 • B₀ d.1), ?_⟩
  rw [map_sum]
  calc
    _ = (B.repr z).support.attach.sum (fun d ↦ (B.repr z d.1) • B d.1) := by
      apply Finset.sum_congr rfl
      intro d _
      change coefficientChangeAt (C i).val.toRingHom a₀ a rfl (c d.1 d.2 • B₀ d.1) = _
      rw [Algebra.smul_def, Algebra.smul_def, ← coefficientHom_eq_algebraMap a₀,
        ← coefficientHom_eq_algebraMap a, map_mul, coordinateChangeAt_basis,
        coefficientChangeAt_coeff]
      rfl
    _ = ∑ d ∈ (B.repr z).support, (B.repr z d) • B d :=
      Finset.sum_attach (B.repr z).support (fun d ↦ (B.repr z d) • B d)
    _ = z := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr z

/-- An actual étale chart of the original affine node has an étale chart
at one coefficient stage of the literal nodal equation. -/
theorem exists_actualEtaleNodalChart_over_coveringSubalgebras
    (hCover : ∀ s : Finset A, ∃ i, ∀ a ∈ s, a ∈ C i)
    {E : Type} [CommRing E] [Algebra (CoordinateRing A a) E]
    [Algebra.Etale (CoordinateRing A a) E] :
    ∃ (i : {i : I // a ∈ C i}) (E₀ : Type) (_ : CommRing E₀)
      (_ : Algebra (actualNodalChartCoefficientMap C a i).range E₀),
      Algebra.Etale (actualNodalChartCoefficientMap C a i).range E₀ ∧
        Nonempty (CoordinateRing A a ⊗[(actualNodalChartCoefficientMap C a i).range] E₀
          ≃ₐ[CoordinateRing A a] E) :=
  exists_actualEtaleModel_over_coveringSubalgebras
    (fun i ↦ (actualNodalChartCoefficientMap C a i).range)
    (actualNodalChartCoefficientRange_covers C a hCover)

end WP.AlgebraicGeometry.MarkedCurves
