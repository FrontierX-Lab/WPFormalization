import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicDualizingFunctional
import Mathlib.FieldTheory.Perfect

/-! The native monic coefficient pairing reads the genuine trace through
the actual derivative, including reducible, inseparable, and nonreduced
monic algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial Matrix

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [Nontrivial R]

private def tailQuotient (p : R[X]) (j : ℕ) : R[X] := p /ₘ X ^ (j + 1)

private theorem tailQuotient_coeff (p : R[X]) (j k : ℕ) :
    (tailQuotient p j).coeff k = p.coeff (k + (j + 1)) := by
  have hmod : (p %ₘ X ^ (j + 1)).coeff (k + (j + 1)) = 0 := by
    apply coeff_eq_zero_of_degree_lt
    apply (degree_modByMonic_lt p (monic_X_pow _)).trans_le
    rw [degree_X_pow]
    exact_mod_cast (Nat.le_add_left (j + 1) k)
  have h := congrArg (fun f : R[X] => f.coeff (k + (j + 1)))
    (modByMonic_add_div p (X ^ (j + 1)))
  rw [coeff_add, hmod, zero_add, coeff_X_pow_mul] at h
  exact h

private theorem evaluateLowDegree {p : R[X]} (hp : p.Monic) (a : R[X])
    (hdeg : a.natDegree < p.natDegree) :
    actualMonogenicDualizingFunctional hp (AdjoinRoot.mk p a) = a.coeff (p.natDegree - 1) := by
  have hd : a.degree < p.degree := by
    rw [degree_eq_natDegree hp.ne_zero]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  change (AdjoinRoot.modByMonicHom hp (AdjoinRoot.mk p a)).coeff (p.natDegree - 1) = _
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hp).mpr hd]

set_option maxHeartbeats 1400000 in
-- The actual dual powers are a triangular polynomial remainder calculation.
private theorem monogenicTailQuotient_dual {p : R[X]} (hp : p.Monic)
    (i j : Fin p.natDegree) :
    actualMonogenicDualizingFunctional hp
      (AdjoinRoot.root p ^ i.val * AdjoinRoot.mk p (tailQuotient p j.val)) =
        if i = j then 1 else 0 := by
  classical
  have hMonic := monic_X_pow (R := R) (j.val + 1)
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  by_cases hij : i.val ≤ j.val
  · have hdeg : (X ^ i.val * tailQuotient p j.val).natDegree < p.natDegree := by
      apply natDegree_mul_le.trans_lt
      rw [natDegree_X_pow, tailQuotient, natDegree_divByMonic p hMonic, natDegree_X_pow]
      have hj := j.isLt
      omega
    rw [evaluateLowDegree hp _ hdeg, coeff_X_pow_mul', ite_eq_left (by have h := i.isLt; omega),
      tailQuotient_coeff]
    by_cases he : i = j
    · have hDegree : p.natDegree - 1 - i.val + (j.val + 1) = p.natDegree := by
        subst j
        have hi := i.isLt
        omega
      rw [ite_eq_left he, hDegree]
      exact hp.leadingCoeff
    · have hStrict : i.val < j.val := lt_of_le_of_ne hij (fun h => he (Fin.ext h))
      rw [ite_eq_right he]
      exact coeff_eq_zero_of_natDegree_lt (by have hi := i.isLt; omega)
  · have hi : j.val + 1 ≤ i.val := by omega
    let r := p %ₘ X ^ (j.val + 1)
    let d := i.val - (j.val + 1)
    have hsplit : X ^ (j.val + 1) * tailQuotient p j.val = p - r :=
      eq_sub_of_add_eq ((add_comm _ _).trans (modByMonic_add_div p (X ^ (j.val + 1))))
    have heq : X ^ i.val * tailQuotient p j.val = X ^ d * (p - r) := by
      rw [← hsplit, ← mul_assoc, ← pow_add]
      congr 2
      omega
    have hN : AdjoinRoot.mk p (X ^ d * (p - r)) = AdjoinRoot.mk p (-(X ^ d * r)) := by
      rw [mul_sub, map_sub, map_neg, map_mul,
        AdjoinRoot.mk_eq_zero.mpr (show p ∣ p from dvd_rfl), mul_zero, zero_sub]
    rw [heq, hN, ite_eq_right (fun h => hij (by rw [h]))]
    by_cases hR : r = 0
    · simp [hR]
    have hRdeg : r.natDegree < j.val + 1 := by
      have hh := degree_modByMonic_lt p hMonic
      change r.degree < degree (X ^ (j.val + 1) : R[X]) at hh
      rw [degree_eq_natDegree hR, degree_X_pow] at hh
      exact_mod_cast hh
    have hDeg : (-(X ^ d * r)).natDegree < p.natDegree - 1 := by
      rw [natDegree_neg]
      apply natDegree_mul_le.trans_lt
      rw [natDegree_X_pow]
      have hi' := i.isLt
      dsimp [d]
      omega
    rw [evaluateLowDegree hp _ (hDeg.trans_le (Nat.sub_le _ _))]
    exact coeff_eq_zero_of_natDegree_lt hDeg

private theorem monogenicCasimir_eq_derivative (p : R[X]) :
    (∑ i ∈ Finset.range p.natDegree, X ^ i * tailQuotient p i) = p.derivative := by
  ext d
  have hterm (i : ℕ) : (X ^ i * tailQuotient p i).coeff d =
      if i ≤ d then p.coeff (d + 1) else 0 := by
    rw [coeff_X_pow_mul', tailQuotient_coeff]
    split_ifs with h
    · congr 1
      omega
    · rfl
  simp only [finsetSum_coeff, hterm, coeff_derivative]
  by_cases hd : d < p.natDegree
  · have hF : (Finset.range p.natDegree).filter (fun i => i ≤ d) = Finset.range (d + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hF]
    simp [nsmul_eq_mul, mul_comm]
  · have hz : p.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hz]

set_option maxHeartbeats 1250000 in
-- The trace in the original power basis contracts with the exact monic Casimir element.
/-- The true trace of multiplication in any monic polynomial algebra
is the original top-remainder coefficient against its derivative. -/
theorem actualMonogenic_trace_eq_coefficient_derivative {p : R[X]} (hp : p.Monic)
    (a : AdjoinRoot p) :
    Algebra.trace R (AdjoinRoot p) a =
      actualMonogenicDualizingFunctional hp (aeval (AdjoinRoot.root p) p.derivative * a) := by
  classical
  let b := (AdjoinRoot.powerBasis' hp).basis
  let q (i : Fin p.natDegree) := AdjoinRoot.mk p (tailQuotient p i.val)
  let x := AdjoinRoot.root p
  have hb (i : Fin p.natDegree) : b i = x ^ i.val := (AdjoinRoot.powerBasis' hp).basis_eq_pow i
  have hRep (i : Fin p.natDegree) (c : AdjoinRoot p) :
      b.repr c i = actualMonogenicDualizingFunctional hp (c * q i) := by
    have h : b.coord i =
        (actualMonogenicDualizingFunctional hp).comp (LinearMap.mulRight R (q i)) := by
      apply b.ext
      intro j
      change b.repr (b j) i = actualMonogenicDualizingFunctional hp (b j * q i)
      rw [Module.Basis.repr_self, Finsupp.single_apply, hb, monogenicTailQuotient_dual hp j i]
    exact DFunLike.congr_fun h c
  have hCas : (∑ i : Fin p.natDegree, x ^ i.val * q i) = aeval x p.derivative := by
    have hh : (∑ i : Fin p.natDegree, X ^ i.val * tailQuotient p i.val) = p.derivative := by
      exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => X ^ j * tailQuotient p j) p.natDegree).trans
        (monogenicCasimir_eq_derivative p)
    rw [AdjoinRoot.aeval_eq, ← hh, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_pow, AdjoinRoot.mk_X, x, q]
  rw [Algebra.trace_eq_matrix_trace b, Algebra.leftMulMatrix_apply, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change ∑ i : Fin p.natDegree, b.repr (a * b i) i = _
  calc
    _ = ∑ i : Fin p.natDegree, actualMonogenicDualizingFunctional hp (a * (x ^ i.val * q i)) := by
      simp only [hRep, hb, mul_assoc]
    _ = actualMonogenicDualizingFunctional hp (a * ∑ i : Fin p.natDegree, x ^ i.val * q i) := by
      rw [Finset.mul_sum, map_sum]
    _ = _ := by rw [hCas, mul_comm]

/-- When the equation derivative is invertible, the original coefficient
functional is true trace after multiplication by its actual inverse. -/
theorem actualMonogenic_coefficient_eq_trace_of_derivativeUnit {p : R[X]} (hp : p.Monic)
    (u : (AdjoinRoot p)ˣ) (hu : (u : AdjoinRoot p) = aeval (AdjoinRoot.root p) p.derivative)
    (a : AdjoinRoot p) :
    actualMonogenicDualizingFunctional hp a = Algebra.trace R (AdjoinRoot p) (↑u⁻¹ * a) := by
  rw [actualMonogenic_trace_eq_coefficient_derivative hp, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- An arbitrary reduced monic algebra over a perfect field has an
invertible equation derivative, including reducible algebras. -/
theorem actualMonogenicDerivative_isUnit_of_reduced {K : Type} [Field K] [PerfectField K]
    {p : K[X]} (hp : p.Monic) [IsReduced (AdjoinRoot p)] :
    IsUnit (aeval (AdjoinRoot.root p) p.derivative) := by
  rcases subsingleton_or_nontrivial (AdjoinRoot p) with h | h
  · let := h
    exact isUnit_of_subsingleton _
  let := h
  let b := AdjoinRoot.powerBasis hp.ne_zero
  have hMin : minpoly K (AdjoinRoot.root p) = p := AdjoinRoot.minpoly_powerBasis_gen_of_monic hp
  have hRad : IsRadical p := hMin ▸ minpoly.isRadical K (AdjoinRoot.root p)
  have hSep : p.Separable := PerfectField.separable_iff_squarefree.mpr (hRad.squarefree hp.ne_zero)
  obtain ⟨f, g, hfg⟩ := hSep
  have hEval := congrArg (aeval (R := K) (AdjoinRoot.root p)) hfg
  rw [map_add, map_mul, map_mul, map_one, AdjoinRoot.aeval_eq p,
    AdjoinRoot.mk_eq_zero.mpr (show p ∣ p from dvd_rfl), mul_zero, zero_add] at hEval
  exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hEval)

end WP.AlgebraicGeometry
