import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPrimitiveColumn
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Field

/-! Scalar valuation and primitive polynomial relations at the original Gauss chart. -/

noncomputable section
set_option autoImplicit false

open IsLocalRing Polynomial TensorProduct
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

section Primitive

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]

private theorem normalizeGround (K : Type) [Field K] [Algebra V K] [IsFractionRing V K]
    {n : ℕ} (v : Fin n → V) (i : Fin n) (hi : v i ≠ 0) :
    ∃ (j : Fin n) (u : Fin n → V), v j ≠ 0 ∧ u j = 1 ∧ ∀ k, v j * u k = v k := by
  have hinj := IsFractionRing.injective V K
  obtain ⟨j, u, hj, hu, he⟩ := actualValuationColumn_normalize V
    (fun k => algebraMap V K (v k)) i (by simpa using hinj.ne hi)
  refine ⟨j, u, fun h => hj (by rw [h, map_zero]), hu, fun k => hinj ?_⟩
  rw [map_mul, mul_comm]
  exact he k

/-- A generic point of the actual closed fibre of a flat polynomial chart contracts
to the generic point of the closed affine line. -/
theorem actualFlatChart_specialGeneric_under (V A : Type) [CommRing V] [IsLocalRing V]
    [CommRing A] [Algebra V A] [Algebra V[X] A] [IsScalarTower V V[X] A]
    [Module.Flat V[X] A] (P : Ideal A)
    (hP : ((maximalIdeal V).map (algebraMap V A)).IsMinimalPrime P) :
    P.under V[X] = (maximalIdeal V).map C := by
  let I := (maximalIdeal V).map (C : V →+* V[X])
  have he : I.map (algebraMap V[X] A) = (maximalIdeal V).map (algebraMap V A) := by
    rw [show I = (maximalIdeal V).map (algebraMap V V[X]) from rfl, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq V V[X] A]
  have hle : I ≤ P.under V[X] := Ideal.map_le_iff_le_comap.mp (he.symm ▸ hP.le)
  let : P.IsPrime := hP.isPrime
  obtain ⟨Q, hQP, hQ, ho⟩ := P.exists_ideal_le_liesOver_of_le
    (p := I) (q := P.under V[X]) hle
  have hm : (maximalIdeal V).map (algebraMap V A) ≤ Q := by
    rw [← he, Ideal.map_le_iff_le_comap]
    exact ho.over.le
  have h : P = Q := le_antisymm (hP.2 ⟨hQ, hm⟩ hQP) hQP
  rw [h]
  exact ho.over.symm

variable {B : Type} [CommRing B] [Algebra V B] [Algebra V[X] B] [IsScalarTower V V[X] B]

/-- At such a point every nonzero polynomial is a nonzero base scalar times a unit. -/
theorem actualGaussChart_factorPolynomial (K : Type) [Field K] [Algebra V K]
    [IsFractionRing V K] (hu : ∀ q : V[X], (∃ i, q.coeff i = 1) →
      IsUnit (algebraMap V[X] B q)) (p : V[X]) (hp : p ≠ 0) :
    ∃ (c : V) (a : B), c ≠ 0 ∧ IsUnit a ∧ algebraMap V B c * a = algebraMap V[X] B p := by
  classical
  let n := p.natDegree + 1
  let i : Fin n := ⟨p.natDegree, Nat.lt_succ_self _⟩
  obtain ⟨j, u, hj, h1, he⟩ := normalizeGround K (fun k : Fin n => p.coeff k) i
    (leadingCoeff_ne_zero.mpr hp)
  have hq : C (p.coeff j) * ofFn n u = p := by
    ext m
    rw [coeff_C_mul]
    by_cases h : m < n
    · rw [ofFn_coeff_eq_val_of_lt u h]
      exact he ⟨m, h⟩
    · rw [ofFn_coeff_eq_zero_of_ge u (le_of_not_gt h), mul_zero,
        coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (le_of_not_gt h))]
  refine ⟨p.coeff j, _, hj, hu (ofFn n u) ⟨j, ?_⟩, ?_⟩
  · rw [ofFn_coeff_eq_val_of_lt u j.isLt]
    exact h1
  · rw [IsScalarTower.algebraMap_apply V V[X] B, ← map_mul]
    exact congrArg (algebraMap V[X] B) hq

end Primitive

section Valued

variable {V D B L : Type} [CommRing V] [IsDomain V] [ValuationRing V] [CommRing D]
    [CommRing B] [Algebra V B] [Algebra D B] [Field L] [Algebra B L] [Algebra D L]
    [IsScalarTower D B L]

private theorem primitiveOverChart (K : Type) [Field K] [Algebra V K] [IsFractionRing V K]
    (hD : ∀ p : D, p ≠ 0 → ∃ (c : V) (a : B), c ≠ 0 ∧ IsUnit a ∧
      algebraMap V B c * a = algebraMap D B p)
    (hu : ∀ c : V, c ≠ 0 → algebraMap B L (algebraMap V B c) ≠ 0)
    (x : L) (hx : IsAlgebraic D x) :
    ∃ q : B[X], aeval x q = 0 ∧ ∃ j, IsUnit (q.coeff j) := by
  classical
  obtain ⟨p, hp, he⟩ := hx
  let n := p.natDegree + 1
  let i : Fin n := ⟨p.natDegree, Nat.lt_succ_self _⟩
  have h (k : Fin n) : ∃ (c : V) (a : B), (c = 0 ↔ p.coeff k = 0) ∧ IsUnit a ∧
      algebraMap V B c * a = algebraMap D B (p.coeff k) := by
    by_cases hz : p.coeff k = 0
    · exact ⟨0, 1, by simp [hz], isUnit_one, by rw [hz, map_zero, map_zero, zero_mul]⟩
    obtain ⟨c, a, hc, ha, hca⟩ := hD _ hz
    exact ⟨c, a, iff_of_false hc hz, ha, hca⟩
  choose c a hc ha hca using h
  have hi : c i ≠ 0 := fun hz => leadingCoeff_ne_zero.mpr hp ((hc i).mp hz)
  obtain ⟨j, u, hj, h1, heq⟩ := normalizeGround K c i hi
  let v := fun k => algebraMap V B (u k) * a k
  let q := ofFn n v
  have hm : C (algebraMap V B (c j)) * q = p.map (algebraMap D B) := by
    ext m
    rw [coeff_C_mul, coeff_map]
    by_cases hmn : m < n
    · rw [show q = ofFn n v from rfl, ofFn_coeff_eq_val_of_lt v hmn]
      let k : Fin n := ⟨m, hmn⟩
      change algebraMap V B (c j) * (algebraMap V B (u k) * a k) = _
      rw [← mul_assoc, ← map_mul, heq k]
      exact hca k
    · rw [show q = ofFn n v from rfl, ofFn_coeff_eq_zero_of_ge v (le_of_not_gt hmn),
        mul_zero, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (le_of_not_gt hmn)), map_zero]
  refine ⟨q, ?_, j, ?_⟩
  · rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq D B L).symm, ← hm,
      map_mul, aeval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (hu _ hj)
  · rw [show q = ofFn n v from rfl, ofFn_coeff_eq_val_of_lt v j.isLt]
    change IsUnit (algebraMap V B (u j) * a j)
    rw [h1, map_one, one_mul]
    exact ha j

end Valued

section Scalars

variable {D K L Γ₀ : Type} [CommRing D] [Field K] [Field L] [Algebra D L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ₀]

private theorem twoTerms (v : Valuation L Γ₀) (p : D[X]) (hp : p ≠ 0)
    (hD : ∀ a : D, a ≠ 0 → algebraMap D L a ≠ 0)
    (x : L) (hx : x ≠ 0) (he : aeval x p = 0) :
    ∃ i ∈ p.support, ∃ j ∈ p.support, i < j ∧
      v (algebraMap D L (p.coeff i) * x ^ i) =
      v (algebraMap D L (p.coeff j) * x ^ j) := by
  let t := fun k => algebraMap D L (p.coeff k) * x ^ k
  have hs : ∑ k ∈ p.support, t k = 0 := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def] at he
    exact he
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image p.support (fun k => v (t k))
    (support_nonempty.mpr hp)
  have hn : v (t i) ≠ 0 :=
    v.ne_zero_iff.mpr (mul_ne_zero (hD _ (mem_support_iff.mp hi)) (pow_ne_zero _ hx))
  by_contra h
  apply hn
  refine (v.map_sum_eq_of_lt (f := t) hi ?_).symm.trans ?_
  · intro j hj
    obtain ⟨hj, hne⟩ := Finset.mem_sdiff.mp hj
    have hji := Finset.notMem_singleton.mp hne
    apply lt_of_le_of_ne (hmax j hj)
    intro heq
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact h ⟨j, hj, i, hi, hlt, heq⟩
    · exact h ⟨i, hi, j, hj, hgt, heq.symm⟩
  · rw [hs, map_zero]

private theorem sameValue [IsAlgClosed K] (v : Valuation L Γ₀)
    (hD : ∀ a : D, a ≠ 0 → algebraMap D L a ≠ 0 ∧
      ∃ b : K, v (algebraMap K L b) = v (algebraMap D L a))
    (x : L) (hx : IsAlgebraic D x) :
    ∃ c : K, v x = v (algebraMap K L c) := by
  by_cases hz : x = 0
  · exact ⟨0, by rw [hz, map_zero (algebraMap K L)]⟩
  obtain ⟨p, hp, he⟩ := hx
  obtain ⟨i, hi, j, hj, hij, heq⟩ := twoTerms v p hp (fun a ha => (hD a ha).1) x hz he
  obtain ⟨_, a, ha⟩ := hD _ (mem_support_iff.mp hi)
  obtain ⟨hb0, b, hb⟩ := hD _ (mem_support_iff.mp hj)
  have hn : 0 < j - i := Nat.sub_pos_of_lt hij
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  refine ⟨c, (pow_left_inj₀ (zero_le : 0 ≤ v x)
    (zero_le : 0 ≤ v (algebraMap K L c)) hn.ne').mp ?_⟩
  conv_rhs => rw [← map_pow, ← map_pow, hc, map_div₀, map_div₀, ha, hb]
  apply (eq_div_iff (v.ne_zero_iff.mpr hb0)).mpr
  apply mul_left_cancel₀ (pow_ne_zero i (v.ne_zero_iff.mpr hz))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hij.le, mul_comm _ (v (algebraMap D L _)),
    mul_comm (v x ^ i)]
  simpa only [map_mul, map_pow] using heq.symm

end Scalars

section Extension

/-- Algebraic extension of the Gauss chart creates no new values when the original
fraction field is algebraically closed. The factor is a unit of the given local ring. -/
theorem actualGaussChart_valuation_of_algebraic (V D B K L : Type)
    [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing D] [CommRing B] [IsDomain B] [IsLocalRing B] [Field K] [Field L]
    [Algebra V K] [IsFractionRing V K] [Algebra K L] [Algebra V B] [Algebra V L]
    [Algebra B L] [IsScalarTower V K L] [IsScalarTower V B L]
    [Algebra D B] [Algebra D L] [IsScalarTower D B L]
    [IsAlgClosed K] [IsIntegrallyClosedIn B L] [Algebra.IsAlgebraic D L]
    (hD : ∀ p : D, p ≠ 0 → ∃ (c : V) (a : B), c ≠ 0 ∧ IsUnit a ∧
      algebraMap V B c * a = algebraMap D B p) :
    IsFractionRing B L ∧ ValuationRing B ∧
      ∀ x : L, ∃ (c : K) (a : B), IsUnit a ∧
        algebraMap K L c * algebraMap B L a = x := by
  have ht (c : V) : algebraMap B L (algebraMap V B c) =
      algebraMap K L (algebraMap V K c) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hu (c : V) (hc : c ≠ 0) : algebraMap B L (algebraMap V B c) ≠ 0 := by
    rw [ht]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hc)
  obtain ⟨hf, hv⟩ := actualLocalPrimitiveRelations_valuation B L fun x =>
    primitiveOverChart K hD hu x (Algebra.IsAlgebraic.isAlgebraic x)
  let v := ValuationRing.valuation B L
  have hd (p : D) (hp : p ≠ 0) : algebraMap D L p ≠ 0 ∧
      ∃ c : K, v (algebraMap K L c) = v (algebraMap D L p) := by
    obtain ⟨c, a, hc, ha, he⟩ := hD p hp
    rw [IsScalarTower.algebraMap_apply D B L, ← he, map_mul]
    refine ⟨mul_ne_zero (hu c hc) (ha.map (algebraMap B L)).ne_zero, algebraMap V K c, ?_⟩
    rw [map_mul, (ValuationRing.integers B L).one_of_isUnit ha, mul_one, ht]
  refine ⟨hf, hv, fun x => ?_⟩
  obtain ⟨c, hc⟩ := sameValue v hd x (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨u, hu⟩ : ∃ u : Bˣ, u • algebraMap K L c = x := Quotient.exact' hc
  refine ⟨c, u, u.isUnit, ?_⟩
  change (u : B) • algebraMap K L c = x at hu
  rw [mul_comm, ← Algebra.smul_def]
  exact hu

end Extension

end WP.AlgebraicGeometry.MarkedCurves
