import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.RingDivision

/-! The true product of coprime monic residue algebras has the simultaneous
polynomial generator at its original factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial
open scoped Function

namespace WP.AlgebraicGeometry

variable {K I : Type} [Field K] [Fintype I] (f : I → K[X])

private abbrev J (i : I) : Ideal K[X] := Ideal.span {f i}

omit [Fintype I] in
private theorem ideals_coprime (hf : Pairwise (IsCoprime on f)) :
    Pairwise (IsCoprime on J f) :=
  fun i j hij => (Ideal.isCoprime_span_singleton_iff (f i) (f j)).mpr (hf hij)

private theorem ideal_product (hf : Pairwise (IsCoprime on f)) :
    Ideal.span ({∏ i, f i} : Set K[X]) = ⨅ i, J f i := by
  classical
  rw [← Ideal.prod_span_singleton]
  have h : (↑(Finset.univ : Finset I) : Set I).Pairwise (IsCoprime on J f) := by
    intro i _ j _ hij
    exact ideals_coprime f hf hij
  simpa only [Finset.mem_univ, iInf_pos] using Ideal.prod_eq_iInf_of_pairwise_isCoprime h

/-- The Chinese remainder isomorphism of the actual monic product algebra,
retaining the scalar action and the original factor generators. -/
def actualCoprimeMonogenicProductEquiv (hf : Pairwise (IsCoprime on f)) :
    AdjoinRoot (∏ i, f i) ≃ₐ[K] (∀ i, AdjoinRoot (f i)) := by
  let u := Ideal.quotientEquivAlgOfEq K (ideal_product f hf)
  let v := Ideal.quotientInfRingEquivPiQuotient (J f) (ideals_coprime f hf)
  refine { u.toRingEquiv.trans v with commutes' := ?_ }
  intro k
  funext i
  change v (u (Ideal.Quotient.mk _ (Polynomial.C k))) i = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rfl

/-- The generator of the monic Chinese remainder algebra is the tuple of
the original generators of the factors. -/
theorem actualCoprimeMonogenicProductEquiv_root (hf : Pairwise (IsCoprime on f)) :
    actualCoprimeMonogenicProductEquiv f hf (AdjoinRoot.root (∏ i, f i)) =
      fun i => AdjoinRoot.root (f i) := by
  funext i
  let u := Ideal.quotientEquivAlgOfEq K (ideal_product f hf)
  let v := Ideal.quotientInfRingEquivPiQuotient (J f) (ideals_coprime f hf)
  change v (u (Ideal.Quotient.mk _ (X : K[X]))) i = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rfl

/-- Distinct residue roots with arbitrary original multiplicities give a
power basis on the product of their actual local monic algebras. -/
def actualDistinctRootResidualProductPowerBasis (s : I → K) (hs : Function.Injective s)
    (m : I → ℕ) : PowerBasis K (∀ i, AdjoinRoot ((X - C (s i)) ^ m i)) := by
  classical
  let f (i : I) := (X - C (s i)) ^ m i
  have hf : Pairwise (IsCoprime on f) := fun i j hij =>
    ((Polynomial.pairwise_coprime_X_sub_C hs) hij).pow
  have hmonic : (∏ i, f i).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)
  exact (AdjoinRoot.powerBasis' hmonic).map (actualCoprimeMonogenicProductEquiv f hf)

end WP.AlgebraicGeometry
