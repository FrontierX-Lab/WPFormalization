import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres
import Mathlib.RingTheory.Localization.Basic

/-! The generic point of a domain lies in the image of any original
injective scalar extension, allowing genuine generic marked stability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A R : Type) [CommRing A] [CommRing R] [Algebra A R] :=
  Spec.map (CommRingCat.ofHom (algebraMap A R))

set_option maxHeartbeats 880000 in
-- The actual localization at the original nonzero ground coefficients is nontrivial.
/-- The original generic point of a domain is hit by the genuine spectrum
map of every injective scalar extension, even if the extension ring is not a domain. -/
theorem actualInjectiveDomainSpecMap_generic_mem_range
    (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    (hAR : Function.Injective (algebraMap A R)) :
    (⊥ : PrimeSpectrum A) ∈ Set.range (scalar A R) := by
  let S := (A⁰).map (algebraMap A R).toMonoidHom
  let T := Localization S
  let : Nontrivial T := ⟨1, 0, by
    intro he
    have h : algebraMap R T 1 = algebraMap R T 0 := by
      simpa only [map_one, map_zero] using he
    obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := S) h
    have h0 : (s : R) = 0 := by simpa only [mul_one, mul_zero] using hs
    obtain ⟨x, hx, hxS⟩ := s.property
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hx)
      (hAR ((show algebraMap A R x = s from hxS).trans (h0.trans (map_zero _).symm)))⟩
  let P : PrimeSpectrum T := Nonempty.some inferInstance
  let x := PrimeSpectrum.comap (algebraMap R T) P
  refine ⟨x, PrimeSpectrum.ext ?_⟩
  apply le_bot_iff.mp
  intro a ha
  rw [Ideal.mem_bot]
  by_contra! hnz
  let b : S := ⟨algebraMap A R a, ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr hnz, rfl⟩⟩
  have hu := IsLocalization.map_units T b
  change algebraMap R T (algebraMap A R a) ∈ P.asIdeal at ha
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)

private theorem scalar_injective_field_at_generic
    (A L : Type) [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hAL : Function.Injective (algebraMap A L)) :
    (scalar A L) (IsLocalRing.closedPoint L) = (⊥ : PrimeSpectrum A) := by
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap A L) (IsLocalRing.maximalIdeal L) = ⊥
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ hAL]

/-- The actual marked automorphisms of the original injective stable
model's geometric generic fibre form a finite type. -/
theorem actualStableScalarModel_generic_finiteMarkedAutomorphisms
    {A R L : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R] [Field L] [Algebra A L]
    {X : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hAR : Function.Injective (algebraMap A R)) (hAL : Function.Injective (algebraMap A L))
    (p : X ⟶ Spec (CommRingCat.of A))
    (E : F.prestable.curve ≅ pullback (scalar A R) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : Fin n → (Spec (CommRingCat.of A) ⟶ X)) (hm : ∀ i, m i ≫ p = 𝟙 _)
    (hRead : ∀ i, F.prestable.marks i ≫ E.hom ≫ pullback.snd _ _ = scalar A R ≫ m i) :
    let a := scalar A L
    Finite (MarkedFamilyIso (pullback.snd p a) (pullback.snd p a)
      (cartesianMarks p a m hm) (cartesianMarks p a m hm)) := by
  apply actualStableScalarModel_finiteMarkedAutomorphisms_at_image F (scalar A R) p E hE m hm hRead
  rw [scalar_injective_field_at_generic A L hAL]
  exact actualInjectiveDomainSpecMap_generic_mem_range A R hAR

end WP.AlgebraicGeometry.MarkedCurves
