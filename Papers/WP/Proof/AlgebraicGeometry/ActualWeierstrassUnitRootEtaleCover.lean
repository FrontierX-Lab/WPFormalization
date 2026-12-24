import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.Rank
import Mathlib.Tactic.Ring

/-! Finite étale covers adjoining the units which normalize the actual short coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R] (a : Rˣ) (n : ℕ)

private abbrev rootPolynomial : R[X] := X ^ (n + 1) - C (↑a⁻¹ : R)

private theorem rootPolynomial_monic : (rootPolynomial a n).Monic :=
  monic_X_pow_sub_C _ (Nat.succ_ne_zero n)

/-- The true coefficient algebra obtained by adjoining a unit root of the inverse coefficient. -/
abbrev actualWeierstrassUnitRootRing := AdjoinRoot (rootPolynomial a n)

set_option maxHeartbeats 1600000 in
-- The derivative and the monic defining relation give an explicit Bézout identity.
private def rootEtalePair (h : IsUnit ((n + 1 : ℕ) : R)) : StandardEtalePair R where
  f := rootPolynomial a n
  monic_f := rootPolynomial_monic a n
  g := 1
  cond := by
    let v := h.unit
    have hv : (v : R) = ((n + 1 : ℕ) : R) := IsUnit.unit_spec _
    have hCoeff : ((n + 1 : ℕ) : R) * ((a : R) * (↑v⁻¹ : R)) = (a : R) := by
      rw [← hv, mul_left_comm, v.mul_inv, mul_one]
    refine ⟨C ((a : R) * (↑v⁻¹ : R)) * X, -C (a : R), 0, ?_⟩
    simp only [rootPolynomial, derivative_sub, derivative_X_pow_succ,
      derivative_C, sub_zero, pow_zero, ← Nat.cast_succ]
    calc
      C (((n + 1 : ℕ) : R)) * X ^ n * (C ((a : R) * (↑v⁻¹ : R)) * X) +
          (X ^ (n + 1) - C (↑a⁻¹ : R)) * -C (a : R) =
        (C (((n + 1 : ℕ) : R)) * C ((a : R) * (↑v⁻¹ : R))) * (X ^ n * X) +
          (X ^ (n + 1) - C (↑a⁻¹ : R)) * -C (a : R) := by ac_rfl
      _ = C (a : R) * X ^ (n + 1) +
          (X ^ (n + 1) - C (↑a⁻¹ : R)) * -C (a : R) := by
        rw [← map_mul, hCoeff, ← pow_succ (X : R[X]) n]
      _ = C (↑a⁻¹ : R) * C (a : R) := by ring
      _ = 1 := by rw [← map_mul, a.inv_mul, map_one]

private def rootEtaleEquiv (h : IsUnit ((n + 1 : ℕ) : R)) :
    (rootEtalePair a n h).Ring ≃ₐ[R] actualWeierstrassUnitRootRing a n := by
  let P := rootEtalePair a n h
  let S := actualWeierstrassUnitRootRing a n
  let t : S := AdjoinRoot.mk P.f P.g
  have ht : t = 1 := (AdjoinRoot.mk P.f).map_one
  let : IsLocalization.Away t S := IsLocalization.away_of_isUnit_of_bijective S
    (ht.symm ▸ isUnit_one) Function.bijective_id
  exact P.equivAwayAdjoinRoot.trans
    ((IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) S).restrictScalars R)

/-- Étaleness of the finite coefficient extension when the normalizing weight is invertible. -/
theorem actualWeierstrassUnitRootRing_etale (h : IsUnit ((n + 1 : ℕ) : R)) :
    Algebra.Etale R (actualWeierstrassUnitRootRing a n) :=
  Algebra.Etale.of_equiv (rootEtaleEquiv a n h)

private theorem root_pow :
    AdjoinRoot.root (rootPolynomial a n) ^ (n + 1) =
      algebraMap R (actualWeierstrassUnitRootRing a n) (↑a⁻¹ : R) := by
  let q := rootPolynomial a n
  have h : AdjoinRoot.mk q (X ^ (n + 1) - C (↑a⁻¹ : R)) = 0 :=
    AdjoinRoot.mk_self (f := q)
  rw [map_sub, map_pow] at h
  exact sub_eq_zero.mp h

private theorem root_isUnit : IsUnit (AdjoinRoot.root (rootPolynomial a n)) := by
  apply isUnit_of_dvd_unit (show AdjoinRoot.root (rootPolynomial a n) ∣
      AdjoinRoot.root (rootPolynomial a n) ^ (n + 1) from ⟨_, pow_succ' _ _⟩)
  rw [root_pow a n]
  exact (a⁻¹).isUnit.map (algebraMap R (actualWeierstrassUnitRootRing a n))

/-- The original adjoined root, equipped with its actual unit structure. -/
def actualWeierstrassUnitRoot : (actualWeierstrassUnitRootRing a n)ˣ := (root_isUnit a n).unit

/-- The actual root scales the original coefficient to one. -/
theorem actualWeierstrassUnitRoot_weightedCoefficient :
    (↑(actualWeierstrassUnitRoot a n) : actualWeierstrassUnitRootRing a n) ^ (n + 1) *
      algebraMap R (actualWeierstrassUnitRootRing a n) (a : R) = 1 := by
  rw [show (↑(actualWeierstrassUnitRoot a n) : actualWeierstrassUnitRootRing a n) =
    AdjoinRoot.root (rootPolynomial a n) from IsUnit.unit_spec (root_isUnit a n), root_pow,
    ← map_mul, a.inv_mul, map_one]

/-- The normalizing coefficient map is finite, étale and surjective over the original base. -/
theorem actualWeierstrassUnitRootCover (h : IsUnit ((n + 1 : ℕ) : R)) :
    let S := actualWeierstrassUnitRootRing a n
    let u := Spec.map (CommRingCat.ofHom (algebraMap R S))
    IsFinite u ∧ Etale u ∧ Surjective u := by
  let S := actualWeierstrassUnitRootRing a n
  let φ := CommRingCat.ofHom (algebraMap R S)
  let : Module.Finite R S :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' (rootPolynomial_monic a n)).basis
  let : Algebra.Etale R S := actualWeierstrassUnitRootRing_etale a n h
  refine ⟨(IsFinite.SpecMap_iff φ).mpr (RingHom.finite_algebraMap.mpr inferInstance), ?_, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Etale) (φ := φ)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  · apply Surjective.mk
    apply (PrimeSpectrum.comap_surjective_iff_injective_of_finite (R := R) (S := S)).mpr
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact fun _ _ _ => hR.elim _ _
    · let : Nontrivial R := hR
      have hDegree : 0 < (rootPolynomial a n).degree := by
        rw [rootPolynomial, degree_X_pow_sub_C (Nat.succ_pos n)]
        exact WithBot.coe_lt_coe.mpr (Nat.succ_pos n)
      exact AdjoinRoot.of.injective_of_monic_of_degree_pos (rootPolynomial_monic a n) hDegree

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
