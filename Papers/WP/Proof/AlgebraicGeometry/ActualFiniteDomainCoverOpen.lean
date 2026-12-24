import Papers.WP.Proof.AlgebraicGeometry.ActualFractionFieldAffineLimit
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.Ideal.GoingUp

/-! A neighbourhood of the generic point of a finite domain cover contains
the entire finite cover over some open neighbourhood of the original generic point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra A B] [Module.Finite A B]

omit [IsDomain A] [IsDomain B] in
/-- The ground map of an actual finite domain cover is a finite morphism. -/
theorem actualFiniteDomainAlgebra_SpecMap_isFinite :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

omit [IsDomain A] [IsDomain B] in
/-- An injective finite domain extension is surjective on actual spectra. -/
theorem actualFiniteDomainAlgebra_SpecMap_surjective
    (hi : Function.Injective (algebraMap A B)) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  let : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hi
  exact ⟨Algebra.IsIntegral.comap_surjective A B⟩

/-- The part of the base whose entire proper cover lies in the chosen open. -/
def actualProperCoverInsideOpen {S T V : Scheme.{0}} (q : T ⟶ S) [IsProper q]
    (s : V ⟶ T) [IsOpenImmersion s] : S.Opens :=
  ⟨(q '' (Set.range s)ᶜ)ᶜ,
    (q.isClosedMap _ (IsOpenImmersion.isOpen_range s).isClosed_compl).isOpen_compl⟩

/-- Restriction of the proper cover to that open factors through the actual
chosen open immersion. -/
theorem exists_actualProperCoverInsideOpen_factor {S T V : Scheme.{0}}
    (q : T ⟶ S) [IsProper q] (s : V ⟶ T) [IsOpenImmersion s] (U : S.Opens)
    (hU : U ≤ actualProperCoverInsideOpen q s) :
    ∃ w : pullback U.ι q ⟶ V, w ≫ s = pullback.snd U.ι q := by
  have hRange : Set.range (pullback.snd U.ι q) ⊆ Set.range s := by
    rintro _ ⟨x, rfl⟩
    by_contra h
    have he := congrArg (fun m : pullback U.ι q ⟶ S ↦ m x)
      (pullback.condition (f := U.ι) (g := q))
    exact hU (pullback.fst U.ι q x).property ⟨pullback.snd U.ι q x, h, he.symm⟩
  exact ⟨IsOpenImmersion.lift s (pullback.snd U.ι q) hRange, IsOpenImmersion.lift_fac _ _ _⟩

/-- The original generic point belongs to the base open on which the finite
cover factors through the original nonempty principal cover open. -/
theorem actualFiniteDomainCover_generic_mem_insideAway (d : B) (hd : d ≠ 0) :
    let q : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A B))
    let s : Spec (CommRingCat.of (Localization.Away d)) ⟶ Spec (CommRingCat.of B) :=
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away d)))
    letI : IsFinite q := actualFiniteDomainAlgebra_SpecMap_isFinite A B
    letI : IsOpenImmersion s :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of B) d
    let g : ↥(Spec (CommRingCat.of A)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)
    g ∈ actualProperCoverInsideOpen q s := by
  intro q s g
  rintro ⟨x, hx, hQ⟩
  have hUnder : x.asIdeal.under A = ⊥ := congrArg PrimeSpectrum.asIdeal hQ
  have hX : x.asIdeal = ⊥ := Ideal.eq_bot_of_under_eq_bot hUnder
  apply hx
  change x ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away d)))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
  change d ∉ x.asIdeal
  rw [hX, Ideal.mem_bot]
  exact hd

end WP.AlgebraicGeometry.MarkedCurves
