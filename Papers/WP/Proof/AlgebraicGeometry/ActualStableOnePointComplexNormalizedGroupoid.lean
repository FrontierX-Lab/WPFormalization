import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointComplexCoarseSpace
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassNormalizedMarkedArrows
import Mathlib.CategoryTheory.Equivalence

/-! The two normalized charts with the original marked arrows over the complex point. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

private def complexNormalizedCoefficients (p : Bool × ℂ) : NonzeroMarkedShortCoefficients :=
  if p.1 then ⟨(1, p.2), Or.inl one_ne_zero⟩ else ⟨(p.2, 1), Or.inr one_ne_zero⟩

/-- Each normalized parameter is represented by its original stable marked projective family. -/
def complexNormalizedStableFamily (p : Bool × ℂ) : ComplexStableOnePointFamily :=
  complexStableOnePointOfCoefficients (complexNormalizedCoefficients p)

/-- The fixed complex normalized chart category retains all original marked isomorphisms. -/
abbrev ComplexNormalizedStableOnePoint :=
  InducedCategory ComplexStableOnePointFamily complexNormalizedStableFamily

/-- The functor from the two normalized charts to the original complex point groupoid. -/
def complexNormalizedStableOnePointFunctor :
    ComplexNormalizedStableOnePoint ⥤ ComplexStableOnePointFamily :=
  inducedFunctor complexNormalizedStableFamily

/-- The arrow of the original chart groupoid records exactly the underlying projective unit. -/
def complexNormalizedStableOnePointArrowUnits (p q : ComplexNormalizedStableOnePoint) :
    (p ⟶ q) ≃
      {u : ℂˣ // (u : ℂ) ^ 4 * (complexNormalizedCoefficients p).val.1 =
          (complexNormalizedCoefficients q).val.1 ∧
        (u : ℂ) ^ 6 * (complexNormalizedCoefficients p).val.2 =
          (complexNormalizedCoefficients q).val.2} :=
  InducedCategory.homEquiv.trans
    (markedCubicIso_weightedUnitsEquiv
      (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num)))

private theorem exists_complex_normalizingUnit (z : ℂ) (hz : z ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ u : ℂˣ, (u : ℂ) ^ n * z = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ hn
  have hw₀ : w ≠ 0 := by
    intro h
    apply inv_ne_zero hz
    rw [← hw, h, zero_pow (Nat.ne_of_gt hn)]
  refine ⟨Units.mk0 w hw₀, ?_⟩
  change w ^ n * z = 1
  rw [hw, inv_mul_cancel₀ hz]

private theorem exists_complexNormalizedClass (p : NonzeroMarkedShortCoefficients) :
    ∃ q : Bool × ℂ,
      complexStableOnePointClassOfCoefficients p =
        complexStableOnePointClassOfCoefficients (complexNormalizedCoefficients q) := by
  apply Or.elim p.property
  · intro hA
    obtain ⟨u, hu⟩ := exists_complex_normalizingUnit p.val.1 hA 4 (by decide)
    refine ⟨(true, (u : ℂ) ^ 6 * p.val.2), ?_⟩
    apply (complexStableOnePointClassOfCoefficients_eq_iff _ _).mpr
    apply (markedShortCoarseReadout_eq_iff_rescale p.property
      (complexNormalizedCoefficients _).property).mpr
    exact ⟨u, hu, rfl⟩
  · intro hB
    obtain ⟨u, hu⟩ := exists_complex_normalizingUnit p.val.2 hB 6 (by decide)
    refine ⟨(false, (u : ℂ) ^ 4 * p.val.1), ?_⟩
    apply (complexStableOnePointClassOfCoefficients_eq_iff _ _).mpr
    apply (markedShortCoarseReadout_eq_iff_rescale p.property
      (complexNormalizedCoefficients _).property).mpr
    exact ⟨u, rfl, hu⟩

/-- Every original stable complex one-pointed genus-one family is marked-isomorphic to
one from the two actual normalized charts, and the functor preserves all marked arrows. -/
def complexNormalizedStableOnePointEquivalence :
    ComplexNormalizedStableOnePoint ≌ ComplexStableOnePointFamily := by
  let hSurj : (inducedFunctor complexNormalizedStableFamily).EssSurj := ⟨fun F => by
    let c := Quotient.mk (isIsomorphicSetoid ComplexStableOnePointFamily) F
    obtain ⟨p, hp⟩ := complexStableOnePointClassOfCoefficients_surjective c
    obtain ⟨q, hq⟩ := exists_complexNormalizedClass p
    exact ⟨q, Quotient.exact (hq.symm.trans hp)⟩⟩
  let : (inducedFunctor complexNormalizedStableFamily).IsEquivalence := { essSurj := hSurj }
  exact (inducedFunctor complexNormalizedStableFamily).asEquivalence

end WP.AlgebraicGeometry.MarkedCurves
