import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarGenericPrestable

/-! An actual generic open of the injective finite stable model retains
its original native genus on every actual field-valued fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A K L : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

private abbrev base := Spec (CommRingCat.of A)
private abbrev η := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)
private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

include K in
omit [IsNoetherianRing A] [IsAlgClosed L] [Algebra.IsAlgebraic K L] in
private theorem geometricGeneric_point_eq : (scalar A L) (IsLocalRing.closedPoint L) = η A := by
  have hi : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap A L) (IsLocalRing.maximalIdeal L) = ⊥
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ hi]

set_option maxHeartbeats 1150000 in
-- Use the original generic field point to select the rank locus on the actual base.
include K in
/-- The arithmetic genus of an original proper curve with a prestable
geometric generic fibre is constant on an actual open containing that point. -/
theorem exists_actualProperCurveGenericGenus_constantOpen {X : Scheme.{0}} {g : ℕ}
    (b : base A ⟶ Spec (CommRingCat.of ℂ))
    (p : X ⟶ base A) [IsProper p]
    (F : PrestableFieldFibre (pullback.fst (scalar A L) p) g) :
    ∃ W : (base A).Opens, η A ∈ W ∧ ∀ x ∈ W, actualFamilyResidueGenus p x = g := by
  let a := scalar A L
  obtain ⟨U, hU, hc⟩ := exists_actualProperCurveGenericGenus_constructibleOpen A K L b p F
  let z : U.toScheme := ⟨η A, hU⟩
  let pU := pullback.snd p U.ι
  let C : Set U.toScheme := {u | actualFamilyResidueGenus pU u = g}
  have hEta : ∀ V : Set U.toScheme, IsOpen V → V.Nonempty → z ∈ V := by
    intro V hV hN
    have hImg : IsOpen (U.ι '' V) := U.ι.isOpenMap V hV
    have hg : IsGenericPoint (η A) (Set.univ : Set (base A)) := by
      rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
      exact PrimeSpectrum.zeroLocus_bot
    obtain ⟨u, hu, he⟩ := (hg.mem_open_set_iff hImg).mpr (by
      rw [Set.univ_inter]
      exact hN.image U.ι)
    have hEq : u = z := U.ι.isOpenEmbedding.injective he
    exact hEq ▸ hu
  have hRank : actualFamilyResidueGenus p (η A) = g := by
    have hMap : a (IsLocalRing.closedPoint L) = η A := geometricGeneric_point_eq A K L
    rw [← hMap, actualFamilyResidueGenus_fieldPoint]
    have hIso := (nativeStructureCohomologyIso (pullback.fst a p) (pullback.snd p a)
      (pullbackSymmetry a p) (pullbackSymmetry_hom_comp_snd a p) 1).finrank_eq
    exact hIso.trans F.genus
  have hz : z ∈ C := (actualFamilyResidueGenus_pullback p U.ι z).trans hRank
  obtain ⟨V, hV, hzV, hVC⟩ := exists_actualOpen_of_mem_constructible_at_generic z hEta C (hc g) hz
  let W : (base A).Opens := ⟨U.ι '' V, U.ι.isOpenMap V hV⟩
  refine ⟨W, ⟨z, hzV, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (actualFamilyResidueGenus_pullback p U.ι u).symm.trans (hVC hu)

include K L in
/-- On an actual open of the original injective stable coefficient model,
every genuine field-valued fibre has finite H¹ and the original genus. -/
theorem exists_actualStableScalarModel_constantGenusOpen
    {R : Type} [CommRing R] [Algebra A R] {X : Scheme.{0}} {g n : ℕ}
    (b : base A ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hAR : Function.Injective (algebraMap A R)) (p : X ⟶ base A)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback (scalar A R) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection) :
    ∃ W : (base A).Opens, η A ∈ W ∧
      ∀ (M : Type) [Field M] (y : Spec (CommRingCat.of M) ⟶ base A),
        y (IsLocalRing.closedPoint M) ∈ W →
        Module.Finite M (nativeStructureCohomology (pullback.snd p y) 1) ∧
          Module.finrank M (nativeStructureCohomology (pullback.snd p y) 1) = g := by
  obtain ⟨G⟩ := actualStableScalarModel_genericPrestable A K L b F hAR p hp E hE
  obtain ⟨W, hW, hConst⟩ := exists_actualProperCurveGenericGenus_constantOpen A K L b p G
  refine ⟨W, hW, fun M _ y hy => ⟨?_, ?_⟩⟩
  · exact actualProperNodalCurve_nativeH1_finite (pullback.snd p y) (hp M y)
  · exact (actualFamilyResidueGenus_fieldPoint p y).symm.trans (hConst _ hy)

end WP.AlgebraicGeometry.MarkedCurves
