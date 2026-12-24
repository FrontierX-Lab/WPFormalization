import Mathlib.RingTheory.Spectrum.Maximal.Localization

/-! Naturality on reduced local rings recovers regular functions on an
integral affine chart, using the intersection of its local rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A scalar attached naturally to local reduced test points of an integral
affine scheme is evaluation of a single element of its coordinate ring. -/
theorem actualLocalTestRegularFunction {R : Type} [CommRing R] [IsDomain R]
    (d : ∀ {C : Type} [CommRing C] [IsReduced C] [IsLocalRing C], (R →+* C) → C)
    (hd : ∀ {C D : Type} [CommRing C] [IsReduced C] [IsLocalRing C]
      [CommRing D] [IsReduced D] [IsLocalRing D] (f : R →+* C) (u : C →+* D),
      u (d f) = d (u.comp f)) :
    ∃ z : R, ∀ {C : Type} [CommRing C] [IsReduced C] [IsLocalRing C] (f : R →+* C),
      d f = f z := by
  let K := FractionRing R
  let f := algebraMap R K
  let S (P : PrimeSpectrum R) :=
    Localization.subalgebra.ofField K _ P.asIdeal.primeCompl_le_nonZeroDivisors
  have loc (P : PrimeSpectrum R) : IsLocalRing (S P) :=
    IsLocalization.AtPrime.isLocalRing (S P) P.asIdeal
  have eq (P : PrimeSpectrum R) :
      (S P).val.toRingHom (d (algebraMap R (S P))) = d f := hd _ _
  have h : d f ∈ (⊥ : Subalgebra R K) := by
    rw [← PrimeSpectrum.iInf_localization_eq_bot R K, Algebra.mem_iInf]
    intro P
    rw [← eq P]
    exact (d (algebraMap R (S P))).property
  obtain ⟨z, hz⟩ := Algebra.mem_bot.mp h
  refine ⟨z, ?_⟩
  intro C _ _ _ u
  let P := PrimeSpectrum.comap u ⟨IsLocalRing.maximalIdeal C, inferInstance⟩
  have hP : d (algebraMap R (S P)) = algebraMap R (S P) z :=
    Subtype.ext ((eq P).trans hz.symm)
  have hu (y : P.asIdeal.primeCompl) : IsUnit (u y) := by
    by_contra hn
    exact y.property hn
  let g : S P →+* C := IsLocalization.lift hu
  have hg : g.comp (algebraMap R (S P)) = u := IsLocalization.lift_comp hu
  have he := hd (algebraMap R (S P)) g
  rw [hg, hP] at he
  exact he.symm.trans (IsLocalization.lift_eq hu _)

end WP.AlgebraicGeometry.MarkedCurves
