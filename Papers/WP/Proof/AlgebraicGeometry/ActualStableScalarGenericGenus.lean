import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveGenericGenusConstructible
import Papers.WP.Proof.AlgebraicGeometry.ActualFamilyResidueGenusDescent

/-! Once finite native H¹ is available on the actual geometric generic
fibre, its genus agrees with the original stable family's genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A constructible set containing a point belonging to every nonempty
open contains an actual open neighbourhood of that point. -/
theorem exists_actualOpen_of_mem_constructible_at_generic {T : Type} [TopologicalSpace T]
    (η : T) (hη : ∀ V : Set T, IsOpen V → V.Nonempty → η ∈ V)
    (C : Set T) (hC : IsConstructible C) (hc : η ∈ C) :
    ∃ V : Set T, IsOpen V ∧ η ∈ V ∧ V ⊆ C := by
  revert hc
  induction C, hC using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun U hu V hv ↦ ⟨hu.1.union hv.1, hu.2.union hv.2⟩,
      fun U hu V hv ↦ ⟨hu.1.inter hv.1, hu.2.inter_isOpen hv.2 hv.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    rintro ⟨hu, hv⟩
    have he : V = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun hn ↦ hv (hη V hV.1 hn))
    exact ⟨U, hU.1, hu, by rw [he, Set.sdiff_empty]⟩
  | sup U _ V _ hU hV =>
    rintro (hu | hv)
    · obtain ⟨W, ho, hw, hs⟩ := hU hu
      exact ⟨W, ho, hw, hs.trans Set.subset_union_left⟩
    · obtain ⟨W, ho, hw, hs⟩ := hV hv
      exact ⟨W, ho, hw, hs.trans Set.subset_union_right⟩

/-- The arithmetic genus on an actual residue fibre equals the original
native rank on any actual field point above it. -/
theorem actualFamilyResidueGenus_fieldPoint {X S : Scheme.{0}}
    (p : X ⟶ S) [IsProper p] {L : Type} [Field L] (y : Spec (CommRingCat.of L) ⟶ S) :
    actualFamilyResidueGenus p (y (IsLocalRing.closedPoint L)) =
      Module.finrank L (nativeStructureCohomology (pullback.snd p y) 1) := by
  let x := y (IsLocalRing.closedPoint L)
  let r : S.residueField x ⟶ CommRingCat.of L :=
    S.descResidueField (Scheme.stalkClosedPointTo y)
  let : Algebra (S.residueField x) L := r.hom.toAlgebra
  have h := (actualProperFibreGenusData_fieldChange (K := S.residueField x) (L := L)
    p (S.fromSpecResidueField x)).2
  have he : Spec.map r ≫ S.fromSpecResidueField x = y :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L S y
  change Module.finrank L (nativeStructureCohomology (pullback.snd p
    (Spec.map r ≫ S.fromSpecResidueField x)) 1) = _ at h
  rw [he] at h
  exact h.symm

variable (A K L : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

private theorem isGenericPoint_Spec_domain (A : Type) [CommRing A] [IsDomain A] :
    IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) Set.univ := by
  rw [IsGenericPoint, PrimeSpectrum.closure_singleton]
  exact PrimeSpectrum.zeroLocus_bot

include K in
omit [IsNoetherianRing A] [IsAlgClosed L] [Algebra.IsAlgebraic K L] in
private theorem scalar_generic_point :
    (scalar A L) (IsLocalRing.closedPoint L) = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) := by
  have hInject : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap A L) (IsLocalRing.maximalIdeal L) = ⊥
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ hInject]

set_option maxHeartbeats 950000 in
-- Compare the schematic generic point and the actual geometric field point explicitly.
include K in
/-- Finite native H¹ on the original geometric generic fibre, together
with the already descended proper flat nodal model, gives the original
prestable fibre of exactly the original stable family's genus. -/
theorem actualStableScalarModel_genericPrestable_of_finiteH1
    {R : Type} [CommRing R] [Algebra A R] {X : Scheme.{0}} {g n : ℕ}
    (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hAR : Function.Injective (algebraMap A R)) (p : X ⟶ Spec (CommRingCat.of A))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback (scalar A R) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (hFin : Module.Finite L (nativeStructureCohomology (pullback.fst (scalar A L) p) 1)) :
    Nonempty (PrestableFieldFibre (pullback.fst (scalar A L) p) g) := by
  let a := scalar A L
  let η : ↥(Spec (CommRingCat.of A)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)
  let : ConnectedSpace ↥(pullback a p) :=
    actualStableScalarModel_connectedGenericFibre A K L F hAR p hp E hE
  let E₁ := pullbackSymmetry a p
  let : ConnectedSpace ↥(pullback p a) := E₁.hom.homeomorph.connectedSpace_iff.mp inferInstance
  let q := pullback.fst a p
  let m := Module.finrank L (nativeStructureCohomology q 1)
  let G : PrestableFieldFibre q m := {
    proper := inferInstance
    dimension := (E₁.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
      (actualProperNodalFieldFibre_dimension_eq_one p hp a)
    constants := actualStableScalarModel_generic_groundConstants A K L F hAR p hp E hE
    finiteH1 := hFin
    genus := rfl
    nodal := atWorstNodal_transport E₁.symm _ (pullbackSymmetry_inv_comp_fst a p) (hp L a) }
  obtain ⟨U, hU, hConstruct⟩ := exists_actualProperCurveGenericGenus_constructibleOpen A K L b p G
  let z : U.toScheme := ⟨η, hU⟩
  let pU := pullback.snd p U.ι
  let C : Set U.toScheme := {x | actualFamilyResidueGenus pU x = g}
  have hη : ∀ V : Set U.toScheme, IsOpen V → V.Nonempty → z ∈ V := by
    intro V hV hN
    have hImg : IsOpen (U.ι '' V) := U.ι.isOpenMap V hV
    have hG : IsGenericPoint η (Set.univ : Set (Spec (CommRingCat.of A))) :=
      isGenericPoint_Spec_domain A
    obtain ⟨x, hx, he⟩ := (hG.mem_open_set_iff hImg).mpr
      (by rw [Set.univ_inter]; exact hN.image U.ι)
    have hEq : x = z := U.ι.isOpenEmbedding.injective he
    exact hEq ▸ hx
  have hDense : DenseRange (scalar A R) := by
    change DenseRange (PrimeSpectrum.comap (algebraMap A R))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hAR]
    exact bot_le
  have hz : z ∈ C := by
    by_contra hn
    obtain ⟨V, ho, hv, hs⟩ := exists_actualOpen_of_mem_constructible_at_generic z hη Cᶜ
      (hConstruct g).compl hn
    obtain ⟨x, hV⟩ := hDense.exists_mem_open (U.ι.isOpenMap V ho) ⟨_, ⟨z, hv, rfl⟩⟩
    have hxImage : scalar A R x ∈ Set.range (scalar A R) := ⟨x, rfl⟩
    obtain ⟨u, hu, he⟩ := hV
    let y := (Spec (CommRingCat.of A)).fromSpecResidueField (U.ι u)
    have hY : y (IsLocalRing.closedPoint _) ∈ Set.range (scalar A R) := by
      rw [(Spec (CommRingCat.of A)).fromSpecResidueField_apply, he]
      exact hxImage
    obtain ⟨_, ⟨J⟩⟩ := actualStableScalarModel_prestableFieldFibre_at_image F (scalar A R) p hp
      E hE y hY
    have hgen : actualFamilyResidueGenus pU u = g :=
      (actualFamilyResidueGenus_pullback p U.ι u).trans J.genus
    exact hs hu hgen
  have hRank : actualFamilyResidueGenus p η = g :=
    (actualFamilyResidueGenus_pullback p U.ι z).symm.trans hz
  have hMap : a (IsLocalRing.closedPoint L) = η := scalar_generic_point A K L
  have hAt : actualFamilyResidueGenus p η =
      Module.finrank L (nativeStructureCohomology (pullback.snd p a) 1) := by
    rw [← hMap]
    exact actualFamilyResidueGenus_fieldPoint p a
  have hIso := (nativeStructureCohomologyIso q (pullback.snd p a) E₁
    (pullbackSymmetry_hom_comp_snd a p) 1).finrank_eq
  have hm : m = g := hIso.symm.trans (hAt.symm.trans hRank)
  exact ⟨hm ▸ G⟩

end WP.AlgebraicGeometry.MarkedCurves
