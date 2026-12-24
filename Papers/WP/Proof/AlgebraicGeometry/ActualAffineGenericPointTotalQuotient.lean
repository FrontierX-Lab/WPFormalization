import Papers.WP.Proof.AlgebraicGeometry.ActualReducedNoetherianTotalQuotient
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalProperties.Reduced

/-! The actual total quotient scheme of an affine reduced Noetherian
scheme is the disjoint union of its canonical generic field points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped nonZeroDivisors Function

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A : Type) [CommRing A] [IsNoetherianRing A] [IsReduced A]

private abbrev AS := Spec (CommRingCat.of A)
private abbrev QS := Spec (CommRingCat.of (FractionRing A))

/-- The exact morphism from the spectrum of the true total quotient. -/
abbrev actualAffineTotalQuotientMap : QS A ⟶ AS A :=
  Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))

private theorem genericPoints_discrete {S : Scheme.{0}} [DiscreteTopology S] (x : S) :
    x ∈ genericPoints S := by
  change closure {x} ∈ irreducibleComponents S
  rw [closure_eq_iff_isClosed.mpr (isClosed_discrete _)]
  refine ⟨isIrreducible_singleton, ?_⟩
  intro T hT hxT
  obtain ⟨y, rfl⟩ := isIrreducible_iff_singleton.mp hT
  have hxy : x = y := hxT (Set.mem_singleton x)
  subst y
  exact le_rfl

private instance totalQuotient_artinian : IsArtinianRing (FractionRing A) :=
  actualReducedNoetherian_totalQuotient_isArtinian A _

private instance totalQuotient_reduced : IsReduced (FractionRing A) :=
  isReduced_localizationPreserves A⁰ _ inferInstance

omit [IsNoetherianRing A] [IsReduced A] in
private theorem totalQuotientMap_preimmersion : IsPreimmersion (actualAffineTotalQuotientMap A) :=
  IsPreimmersion.of_isLocalization A⁰

private theorem totalQuotientMap_generic (q : QS A) :
    actualAffineTotalQuotientMap A q ∈ genericPoints (AS A) := by
  have hq : q.asIdeal ∈ minimalPrimes (FractionRing A) := by
    have h := genericPoints_discrete q
    change closure ({q} : Set (PrimeSpectrum (FractionRing A))) ∈ irreducibleComponents _ at h
    rwa [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes,
      PrimeSpectrum.vanishingIdeal_singleton] at h
  change closure ({actualAffineTotalQuotientMap A q} : Set (PrimeSpectrum A)) ∈
    irreducibleComponents _
  rw [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes, PrimeSpectrum.vanishingIdeal_singleton]
  have h := IsLocalization.minimalPrimes_map A⁰ (FractionRing A) (⊥ : Ideal A)
  rw [Ideal.map_bot] at h
  change q.asIdeal ∈ Ideal.under A ⁻¹' minimalPrimes A
  exact h ▸ hq

/-- The points of the true total quotient identify with the original
actual generic points. -/
def actualAffineTotalQuotientPointEquiv : QS A ≃ genericPoints (AS A) := by
  let f := actualAffineTotalQuotientMap A
  let _ : IsPreimmersion f := totalQuotientMap_preimmersion A
  refine Equiv.ofBijective (fun q ↦ ⟨f q, totalQuotientMap_generic A q⟩) ⟨?_, ?_⟩
  · intro q r h
    exact f.isEmbedding.injective (congrArg Subtype.val h)
  · intro x
    have hx : x.val.asIdeal ∈ minimalPrimes A := by
      have h := x.property
      change closure ({x.val} : Set (PrimeSpectrum A)) ∈ irreducibleComponents _ at h
      rwa [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes,
        PrimeSpectrum.vanishingIdeal_singleton] at h
    have hr : x.val ∈ Set.range f := by
      change x.val ∈ Set.range (PrimeSpectrum.comap (algebraMap A (FractionRing A)))
      rw [PrimeSpectrum.localization_comap_range (FractionRing A) A⁰]
      exact (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hx).symm
    obtain ⟨q, hq⟩ := hr
    exact ⟨q, Subtype.ext hq⟩

private theorem discrete_fromSpecStalk_isOpenImmersion {S : Scheme.{0}}
    [DiscreteTopology S] [IsReduced S] (q : S) : IsOpenImmersion (S.fromSpecStalk q) := by
  let f := S.fromSpecStalk q
  have hEmb : IsOpenEmbedding f := ⟨f.isEmbedding, isOpen_discrete _⟩
  let _ (z : Spec (S.presheaf.stalk q)) : IsIso (f.stalkMap z) := by
    let _ : Field (S.presheaf.stalk (f z)) :=
      (isField_stalk_of_closure_mem_irreducibleComponents S _
        (genericPoints_discrete (f z))).toField
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(f.stalkMap z).hom.injective, f.stalkMap_surjective z⟩
  exact IsOpenImmersion.of_isIso_stalkMap f hEmb

private def discreteGenericCoproductIso (S : Scheme.{0}) [DiscreteTopology S] [IsReduced S] :
    (∐ fun q : S ↦ Spec (S.presheaf.stalk q)) ≅ S := by
  let f := S.fromSpecStalk
  let _ (q : S) : IsOpenImmersion (f q) := discrete_fromSpecStalk_isOpenImmersion q
  have hRange (q : S) : ((f q).opensRange : Set S) = {q} := by
    let _ : Field (S.presheaf.stalk q) :=
      (isField_stalk_of_closure_mem_irreducibleComponents S q (genericPoints_discrete q)).toField
    have : Subsingleton ↥(Spec (S.presheaf.stalk q)) :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
    ext x
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, ?_⟩
    · rw [Subsingleton.elim z (IsLocalRing.closedPoint (S.presheaf.stalk q)),
        show f q (IsLocalRing.closedPoint (S.presheaf.stalk q)) = q from
          S.fromSpecStalk_closedPoint] at hz
      exact hz.symm
    · intro hx
      refine ⟨IsLocalRing.closedPoint (S.presheaf.stalk q), ?_⟩
      exact S.fromSpecStalk_closedPoint.trans hx.symm
  have hCov : ⨆ q, (f q).opensRange = ⊤ := by
    apply top_unique
    intro q _
    refine Opens.mem_iSup.mpr ⟨q, ?_⟩
    change q ∈ ((f q).opensRange : Set S)
    rw [hRange]
    exact Set.mem_singleton q
  have hDisj : Pairwise (Disjoint on (fun q ↦ (f q).opensRange)) := by
    intro q r hne
    apply Opens.coe_disjoint.mp
    rw [hRange q, hRange r]
    exact Set.disjoint_singleton.mpr hne
  have hCol := nonempty_isColimit_cofanMk_of f hCov hDisj
  let _ : IsIso (Sigma.desc f) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk S f)).mp hCol
  exact asIso (Sigma.desc f)

private instance totalQuotientMap_genericStalk_isIso (q : QS A) :
    IsIso ((actualAffineTotalQuotientMap A).stalkMap q) := by
  let f := actualAffineTotalQuotientMap A
  let _ : IsPreimmersion f := totalQuotientMap_preimmersion A
  let _ : Field ((AS A).presheaf.stalk (f q)) :=
    (isField_stalk_of_closure_mem_irreducibleComponents (AS A) _
      (totalQuotientMap_generic A q)).toField
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(f.stalkMap q).hom.injective, f.stalkMap_surjective q⟩

private abbrev genericStalkSpec (x : genericPoints (AS A)) := Spec ((AS A).presheaf.stalk x.val)
private abbrev genericStalkMap (x : genericPoints (AS A)) := (AS A).fromSpecStalk x.val

/-- The disjoint union of the exact original generic stalk spectra is
the spectrum of the true total quotient ring, over the original ring. -/
def actualAffineTotalQuotientGenericCoproductIso :
    (∐ genericStalkSpec A) ≅ QS A :=
  (Sigma.reindex (actualAffineTotalQuotientPointEquiv A) (genericStalkSpec A)).symm ≪≫
    Sigma.mapIso (fun q ↦
      (asIso (Spec.map ((actualAffineTotalQuotientMap A).stalkMap q))).symm) ≪≫
      discreteGenericCoproductIso (QS A)

/-- The comparison retains each exact original generic stalk map. -/
theorem actualAffineTotalQuotientGenericCoproductIso_over :
    (actualAffineTotalQuotientGenericCoproductIso A).hom ≫ actualAffineTotalQuotientMap A =
      Sigma.desc (genericStalkMap A) := by
  apply Sigma.hom_ext
  intro x
  obtain ⟨q, rfl⟩ := (actualAffineTotalQuotientPointEquiv A).surjective x
  simp only [actualAffineTotalQuotientGenericCoproductIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Sigma.ι_reindex_inv_assoc, Sigma.ι_mapIso_hom_assoc, Sigma.ι_comp_desc,
    discreteGenericCoproductIso, asIso_hom]
  let f := actualAffineTotalQuotientMap A
  let D := fun y : QS A ↦ Spec ((QS A).presheaf.stalk y)
  change inv (Spec.map (f.stalkMap q)) ≫ Sigma.ι D q ≫
    Sigma.desc (QS A).fromSpecStalk ≫ f = (AS A).fromSpecStalk (f q)
  rw [← Category.assoc (Sigma.ι D q), Sigma.ι_comp_desc]
  rw [IsIso.inv_comp_eq]
  exact (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm

end WP.AlgebraicGeometry.MarkedCurves
