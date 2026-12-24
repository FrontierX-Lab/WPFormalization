import Papers.WP.Proof.AlgebraicGeometry.ActualWeierstrassRescaleCoordinateRing
import Mathlib.RingTheory.Etale.StandardEtale

/-! The original marked short-cubic isomorphism algebra is finite and
unramified on the whole punctured pair of affine coefficient planes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial LaurentPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R]

private theorem powers_unimodular (A B : R)
    (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I)) :
    ∃ c d : R, c * A ^ 3 + d * B ^ 2 = 1 := by
  let I := Ideal.span {A ^ 3, B ^ 2}
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨J, hm, hIJ⟩ := Ideal.exists_le_maximal I hn
    apply h J hm.isPrime
    exact ⟨hm.isPrime.mem_of_pow_mem 3 (hIJ (Ideal.subset_span (Set.mem_insert _ _))),
      hm.isPrime.mem_of_pow_mem 2 (hIJ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))⟩
  apply Ideal.mem_span_pair.mp
  change (1 : R) ∈ I
  simp [hI]

private theorem weighted_power_projection {Q : Type} [CommRing Q] [Algebra R Q]
    (A B A' B' c d : R) (x : Q)
    (h : c * A ^ 3 + d * B ^ 2 = 1)
    (hA : x ^ 4 * algebraMap R Q A = algebraMap R Q A')
    (hB : x ^ 6 * algebraMap R Q B = algebraMap R Q B') :
    x ^ 12 = algebraMap R Q (c * A' ^ 3 + d * B' ^ 2) := by
  have ha := congrArg (fun t : Q => t ^ 3) hA
  have hb := congrArg (fun t : Q => t ^ 2) hB
  simp only [mul_pow, ← pow_mul, ← map_pow] at ha hb
  calc
    x ^ 12 = x ^ 12 * algebraMap R Q (c * A ^ 3 + d * B ^ 2) := by rw [h, map_one, mul_one]
    _ = algebraMap R Q c * (x ^ 12 * algebraMap R Q (A ^ 3)) +
        algebraMap R Q d * (x ^ 12 * algebraMap R Q (B ^ 2)) := by
      rw [map_add, map_mul, map_mul]
      ring
    _ = _ := by rw [ha, hb, ← map_mul, ← map_mul, ← map_add]

variable (A B A' B' : R)

private abbrev Q := actualWeierstrassRescaleCoordinateRing A B A' B'
private abbrev π := Ideal.Quotient.mkₐ R (actualWeierstrassRescaleIdeal A B A' B')
private abbrev weightedCoordinate :=
  actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B'
    (AlgHom.id R (Q A B A' B'))

private abbrev t := (weightedCoordinate A B A' B').val

private theorem weightedCoordinate_val :
    (↑(t A B A' B') : Q A B A' B') = π A B A' B' (LaurentPolynomial.T 1) := by
  change π A B A' B' ((LaurentPolynomial.isUnit_T (R := R) 1).unit : LaurentPolynomial R) = _
  exact congrArg (π A B A' B') (IsUnit.unit_spec (LaurentPolynomial.isUnit_T (R := R) 1))
private abbrev x := (t A B A' B' : Q A B A' B')

private theorem inverse_coordinate :
    π A B A' B' (LaurentPolynomial.T (-1)) = (↑(t A B A' B')⁻¹ : Q A B A' B') := by
  apply (t A B A' B').isUnit.mul_right_inj.mp
  change x A B A' B' * π A B A' B' (LaurentPolynomial.T (-1)) =
    x A B A' B' * (↑(t A B A' B')⁻¹ : Q A B A' B')
  rw [(t A B A' B').mul_inv]
  change (↑(t A B A' B') : Q A B A' B') * π A B A' B' (LaurentPolynomial.T (-1)) = 1
  rw [weightedCoordinate_val, ← map_mul, ← LaurentPolynomial.T_add,
    show (1 : ℤ) + -1 = 0 by decide, LaurentPolynomial.T_zero, map_one]

private theorem coordinate_surjective {D : Type} [CommRing D] [Algebra R D]
    (f : D →ₐ[R] Q A B A' B')
    (h : π A B A' B' (LaurentPolynomial.T 1) ∈ f.range)
    (hInv : π A B A' B' (LaurentPolynomial.T (-1)) ∈ f.range) :
    Function.Surjective f := by
  intro q
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  change π A B A' B' z ∈ f.range
  refine LaurentPolynomial.induction_on z ?_ ?_ ?_ ?_
  · intro a
    rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
    exact f.range.algebraMap_mem a
  · intro p q hp hq
    rw [map_add]
    exact f.range.add_mem hp hq
  · intro n a ha
    change π A B A' B' (LaurentPolynomial.C a * LaurentPolynomial.T ((n : ℤ) + 1)) ∈ f.range
    rw [LaurentPolynomial.T_add, ← mul_assoc, map_mul]
    exact f.range.mul_mem ha h
  · intro n a ha
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc, map_mul]
    exact f.range.mul_mem ha hInv

private def powerRoot (r : R) : R[X] := X ^ 12 - Polynomial.C r

private def powerEtalePair (r : R) (h₁₂ : IsUnit (12 : R)) : StandardEtalePair R where
  f := powerRoot r
  monic_f := monic_X_pow_sub_C r (by decide)
  g := X
  cond := by
    refine ⟨Polynomial.C (↑h₁₂.unit⁻¹ : R), 0, 11, ?_⟩
    have h : (12 : R) * (↑h₁₂.unit⁻¹ : R) = 1 := by
      calc
        (12 : R) * (↑h₁₂.unit⁻¹ : R) = (↑h₁₂.unit : R) * (↑h₁₂.unit⁻¹ : R) :=
          congrArg (fun q : R => q * (↑h₁₂.unit⁻¹ : R)) (IsUnit.unit_spec h₁₂).symm
        _ = 1 := h₁₂.unit.mul_inv
    simp only [powerRoot, derivative_sub, derivative_X_pow, derivative_C, sub_zero, mul_zero,
      add_zero, Nat.reduceSub, Nat.cast_ofNat]
    calc
      Polynomial.C (12 : R) * X ^ 11 * Polynomial.C (↑h₁₂.unit⁻¹ : R) =
          Polynomial.C (12 : R) * Polynomial.C (↑h₁₂.unit⁻¹ : R) * X ^ 11 := by ring
      _ = X ^ 11 := by rw [← map_mul, h, map_one, one_mul]

/-- Both actual geometric puncture hypotheses suffice for the same
representing scheme, including overlaps normalized in different coefficients. -/
theorem actualWeierstrassRescaleCoordinateRing_finiteUnramified_punctured
    (h : ∀ I : Ideal R, I.IsPrime → ¬ (A ∈ I ∧ B ∈ I))
    (h' : ∀ I : Ideal R, I.IsPrime → ¬ (A' ∈ I ∧ B' ∈ I))
    (h₁₂ : IsUnit (12 : R)) :
    Module.Finite R (Q A B A' B') ∧ Algebra.Unramified R (Q A B A' B') := by
  obtain ⟨c, d, hc⟩ := powers_unimodular A B h
  obtain ⟨c', d', hc'⟩ := powers_unimodular A' B' h'
  let r := c * A' ^ 3 + d * B' ^ 2
  let r' := c' * A ^ 3 + d' * B ^ 2
  let w := x A B A' B'
  let u := t A B A' B'
  let S := Q A B A' B'
  let a := algebraMap R S
  have hW := (weightedCoordinate A B A' B').property
  have hA : w ^ 4 * a A = a A' := hW.1
  have hB : w ^ 6 * a B = a B' := hW.2
  have hWInv (i : ℕ) {q p : S} (he : w ^ i * q = p) : (↑u⁻¹ : S) ^ i * p = q := by
    rw [← he, ← mul_assoc, ← mul_pow, u.inv_mul, one_pow, one_mul]
  have hw : w ^ 12 = a r := weighted_power_projection A B A' B' c d w hc hA hB
  have hw' : (↑u⁻¹ : S) ^ 12 = a r' :=
    weighted_power_projection A' B' A B c' d' _ hc' (hWInv 4 hA) (hWInv 6 hB)
  let P := powerRoot r
  let G := AdjoinRoot P
  have hEval : P.eval₂ a w = 0 := by simpa [P, powerRoot] using sub_eq_zero.mpr hw
  let e := AdjoinRoot.liftAlgHom P (Algebra.ofId R S) w hEval
  have hX : e (AdjoinRoot.root P) = w := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hwInv : w ^ 11 * a r' = (↑u⁻¹ : S) := by
    have hpInv : (↑u⁻¹ : S) ^ 12 = (↑u⁻¹ : S) ^ 11 * (↑u⁻¹ : S) := pow_succ _ 11
    have huInv : w * (↑u⁻¹ : S) = 1 := u.mul_inv
    rw [← hw', hpInv, ← mul_assoc, ← mul_pow, huInv, one_pow, one_mul]
  have hs : Function.Surjective e := coordinate_surjective A B A' B' e
    ⟨AdjoinRoot.root P, hX.trans (weightedCoordinate_val A B A' B')⟩ (by
      refine ⟨(AdjoinRoot.root P) ^ 11 * algebraMap R G r', ?_⟩
      rw [map_mul, map_pow]
      change (e (AdjoinRoot.root P)) ^ 11 * e (algebraMap R G r') = _
      rw [hX, AlgHom.commutes, hwInv, inverse_coordinate])
  let : Module.Finite R G := Module.Finite.of_basis
    (AdjoinRoot.powerBasisAux' (monic_X_pow_sub_C r (by decide : 12 ≠ 0)))
  let : Module.Finite R S := Module.Finite.of_surjective e.toLinearMap hs
  let E := powerEtalePair r h₁₂
  have hp : E.HasMap w := by
    constructor
    · simpa [E, powerEtalePair, powerRoot] using sub_eq_zero.mpr hw
    · change IsUnit (Polynomial.aeval w (X : R[X]))
      rw [Polynomial.aeval_X]
      exact u.isUnit
  have hx : E.lift w hp E.X = w := E.lift_X w hp
  have hInv : E.lift w hp (↑E.hasMap_X.2.unit⁻¹ : E.Ring) = (↑u⁻¹ : S) := by
    apply u.isUnit.mul_right_inj.mp
    change w * _ = w * _
    have hv := E.hasMap_X.2.unit.mul_inv
    have hVal : (E.hasMap_X.2.unit : E.Ring) = E.X :=
      (IsUnit.unit_spec E.hasMap_X.2).trans (Polynomial.aeval_X E.X)
    rw [hVal] at hv
    let invCoordinate : E.Ring := (↑E.hasMap_X.2.unit⁻¹ : E.Ring)
    let liftMap := E.lift w hp
    change w * liftMap invCoordinate = w * (↑u⁻¹ : S)
    calc
      _ = liftMap E.X * liftMap invCoordinate :=
        congrArg (fun z : S => z * liftMap invCoordinate) hx.symm
      _ = liftMap (E.X * invCoordinate) := (map_mul liftMap _ _).symm
      _ = 1 := (congrArg liftMap hv).trans (map_one liftMap)
      _ = _ := u.mul_inv.symm
  have hh : Function.Surjective (E.lift w hp) := coordinate_surjective A B A' B' (E.lift w hp)
    ⟨E.X, hx.trans (weightedCoordinate_val A B A' B')⟩
    ⟨↑E.hasMap_X.2.unit⁻¹, hInv.trans (inverse_coordinate A B A' B').symm⟩
  let : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.of_surjective (E.lift w hp) hh
  exact ⟨inferInstance, ⟨inferInstance, inferInstance⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
