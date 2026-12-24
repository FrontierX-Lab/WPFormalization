import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual affine coordinate ring for the original weighted Weierstrass isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  (A B A' B' : R)

private abbrev L (R : Type) [CommRing R] := LaurentPolynomial R

private abbrev W (R : Type) [CommRing R] : L R := LaurentPolynomial.T 1

private abbrev relA : L R := W R ^ 4 * LaurentPolynomial.C A - LaurentPolynomial.C A'

private abbrev relB : L R := W R ^ 6 * LaurentPolynomial.C B - LaurentPolynomial.C B'

/-- The literal two coefficient equations inside the Laurent coefficient algebra. -/
def actualWeierstrassRescaleIdeal : Ideal (L R) := Ideal.span {relA A A', relB B B'}

/-- The original coefficient ring representing short rescalings. -/
abbrev actualWeierstrassRescaleCoordinateRing := L R ⧸ actualWeierstrassRescaleIdeal A B A' B'

/-- The actual weighted unit solutions over a given original coefficient algebra. -/
abbrev ActualWeierstrassWeightedUnits {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (A B A' B' : R) :=
  {u : Sˣ // (u : S) ^ 4 * algebraMap R S A = algebraMap R S A' ∧
    (u : S) ^ 6 * algebraMap R S B = algebraMap R S B'}

private abbrev Q := actualWeierstrassRescaleCoordinateRing A B A' B'

private abbrev π := Ideal.Quotient.mkₐ R (actualWeierstrassRescaleIdeal A B A' B')

private def t : (Q A B A' B')ˣ :=
  (LaurentPolynomial.isUnit_T (R := R) 1).unit.map (π A B A' B').toMonoidHom

private theorem t_val : (↑(t A B A' B') : Q A B A' B') = π A B A' B' (W R) :=
  congrArg (π A B A' B') (IsUnit.unit_spec (LaurentPolynomial.isUnit_T (R := R) 1))

private def evalWeight (u : Sˣ) : L R →ₐ[R] S where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap R S) u
  commutes' r := by
    change LaurentPolynomial.eval₂ (algebraMap R S) u (algebraMap R (L R) r) = _
    rw [← LaurentPolynomial.C_eq_algebraMap]
    exact LaurentPolynomial.eval₂_C _ _ _

private theorem evalWeight_T (u : Sˣ) : evalWeight u (W R) = (u : S) := by
  change LaurentPolynomial.eval₂ (algebraMap R S) u (LaurentPolynomial.T 1) = (u : S)
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, LaurentPolynomial.eval₂_T_n, pow_one]

private theorem evalWeight_C (u : Sˣ) (r : R) :
    evalWeight u (LaurentPolynomial.C r) = algebraMap R S r :=
  LaurentPolynomial.eval₂_C _ _ _

private theorem laurentAlgHom_ext {f g : L R →ₐ[R] S} (h : f (W R) = g (W R)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : R[X]))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap, AlgHom.coe_toRingHom,
      AlgHom.commutes]
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X, AlgHom.coe_toRingHom] using h

private def solutionToHom (u : ActualWeierstrassWeightedUnits (S := S) A B A' B') :
    Q A B A' B' →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ (evalWeight u.val) (fun p hp => by
    have h : actualWeierstrassRescaleIdeal A B A' B' ≤
        RingHom.ker (evalWeight u.val).toRingHom := by
      apply Ideal.span_le.mpr
      rw [Set.pair_subset_iff]
      constructor
      · change evalWeight u.val (relA A A') = 0
        rw [relA, map_sub, map_mul, map_pow, evalWeight_T, evalWeight_C,
          evalWeight_C, u.property.1, sub_self]
      · change evalWeight u.val (relB B B') = 0
        rw [relB, map_sub, map_mul, map_pow, evalWeight_T, evalWeight_C,
          evalWeight_C, u.property.2, sub_self]
    exact h hp)

private theorem solutionToHom_comp_π (u : ActualWeierstrassWeightedUnits (S := S) A B A' B') :
    (solutionToHom A B A' B' u).comp (π A B A' B') = evalWeight u.val :=
  Ideal.Quotient.liftₐ_comp _ _ _

private def homToSolution (f : Q A B A' B' →ₐ[R] S) :
    ActualWeierstrassWeightedUnits (S := S) A B A' B' := by
  let u := (t A B A' B').map f.toMonoidHom
  have hf (r : R) : (f.comp (π A B A' B')) (LaurentPolynomial.C r) = algebraMap R S r := by
    rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
  have hu : (u : S) = (f.comp (π A B A' B')) (W R) := congrArg f (t_val A B A' B')
  have hA : (π A B A' B') (relA A A') = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert _ _))
  have hB : (π A B A' B') (relB B B') = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hQA : (f.comp (π A B A' B')) (relA A A') = 0 := by
    rw [AlgHom.comp_apply, hA, map_zero]
  have hQB : (f.comp (π A B A' B')) (relB B B') = 0 := by
    rw [AlgHom.comp_apply, hB, map_zero]
  refine ⟨u, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · rw [relA, map_sub, map_mul, map_pow, ← hu, hf, hf] at hQA
    exact hQA
  · rw [relB, map_sub, map_mul, map_pow, ← hu, hf, hf] at hQB
    exact hQB

/-- The original affine coordinate algebra represents the actual weighted unit solutions,
including nilpotent coefficients and arbitrary scalar algebras. -/
def actualWeierstrassRescaleCoordinateRing_homEquiv :
    (actualWeierstrassRescaleCoordinateRing A B A' B' →ₐ[R] S) ≃
      ActualWeierstrassWeightedUnits (S := S) A B A' B' where
  toFun := homToSolution A B A' B'
  invFun := solutionToHom A B A' B'
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    rw [solutionToHom_comp_π]
    apply laurentAlgHom_ext
    rw [evalWeight_T]
    exact congrArg f (t_val A B A' B')
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    change solutionToHom A B A' B' u (↑(t A B A' B') : Q A B A' B') = (u.val : S)
    rw [t_val]
    change ((solutionToHom A B A' B' u).comp (π A B A' B')) (W R) = (u.val : S)
    rw [solutionToHom_comp_π, evalWeight_T]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
