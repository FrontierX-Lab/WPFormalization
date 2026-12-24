import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

/-! Full physical area on the literal actual convex cores. Core Borelness is
proved from the invariant closed hull, rather than added as a source field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

lemma coreDomain_deck_invariant (Gamma : SurfaceGroup) (g : Gamma.val.group) (z : ℍ)
    (hz : z∈CoreCover.coreDomain Gamma.val.group) : (g:PSL2) • z∈CoreCover.coreDomain Gamma.val.group := by
  have hmap : Gamma.val.group.map (MulAut.conj (g:PSL2)).toMonoidHom=Gamma.val.group :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Gamma.val.group.le_normalizer g.property)
  rw [conjugate_coreDomain Gamma Gamma (g:PSL2) hmap]
  exact ⟨z,hz,rfl⟩

lemma preimage_convexCoreRegion (Gamma : SurfaceGroup) :
    projection Gamma ⁻¹' convexCoreRegion Gamma=CoreCover.coreDomain Gamma.val.group := by
  ext z
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨g,hg⟩:=(projection_eq_iff Gamma w z).mp he
    change (g:PSL2) • w=z at hg
    exact hg ▸ coreDomain_deck_invariant Gamma g w hw
  · intro hz
    exact ⟨z,hz,rfl⟩

lemma isClosed_convexCoreRegion (Gamma : SurfaceGroup) : IsClosed (convexCoreRegion Gamma) := by
  apply (isOpenQuotientMap_projection Gamma).isQuotientMap.isCoinducing.isClosed_preimage.mp
  rw [preimage_convexCoreRegion]
  exact CoreCover.coreDomain_closed Gamma.val.group

lemma measurableSet_convexCoreRegion (Gamma : SurfaceGroup) : MeasurableSet (convexCoreRegion Gamma) :=
  (isClosed_convexCoreRegion Gamma).measurableSet

lemma measurable_conjugateCoreEquiv (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    Measurable (conjugateCoreEquiv Gamma Lambda C hC) :=
  ((measurable_conjugatePoint Gamma Lambda C hC).comp measurable_subtype_coe).subtype_mk

/-- The actual comap areas on the WHOLE convex cores, including boundary. -/
theorem conjugateCore_measurePreserving (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (hGamma : QuotientGeometrySpecification Gamma) (hLambda : QuotientGeometrySpecification Lambda) :
    MeasurePreserving (conjugateCoreEquiv Gamma Lambda C hC) (coreArea Gamma) (coreArea Lambda) := by
  have hG:=measurableSet_convexCoreRegion Gamma
  have hL:=measurableSet_convexCoreRegion Lambda
  have hm:=measurable_conjugateCoreEquiv Gamma Lambda C hC
  have hp : conjugatePoint Gamma Lambda C hC ⁻¹' convexCoreRegion Lambda=convexCoreRegion Gamma :=
    Set.ext fun x => (conjugate_mem_coreRegion Gamma Lambda C hC x).symm
  have hr:=(conjugatePoint_measurePreserving Gamma Lambda C hC hGamma hLambda).restrict_preimage hL
  rw [hp] at hr
  have hc:=hr.comp (measurePreserving_subtype_coe (μa:=area Gamma) hG)
  refine ⟨hm,?_⟩
  apply (MeasurableEmbedding.subtype_coe hL).map_injective
  rw [Measure.map_map measurable_subtype_coe hm]
  change (coreArea Gamma).map (conjugatePoint Gamma Lambda C hC ∘ Subtype.val)=
    (coreArea Lambda).map Subtype.val
  have hcm : (coreArea Gamma).map (conjugatePoint Gamma Lambda C hC ∘ Subtype.val)=
      (area Lambda).restrict (convexCoreRegion Lambda) := hc.map_eq
  rw [hcm,coreArea_map Lambda hL]

def conjugateCoreIsometry (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (hGamma : QuotientGeometrySpecification Gamma) (hLambda : QuotientGeometrySpecification Lambda) :
    letI:=metricSpaceFromSpecification Gamma hGamma
    letI:=metricSpaceFromSpecification Lambda hLambda
    CorePoint Gamma ≃ᵢ CorePoint Lambda := by
  letI:=metricSpaceFromSpecification Gamma hGamma
  letI:=metricSpaceFromSpecification Lambda hLambda
  refine ⟨conjugateCoreEquiv Gamma Lambda C hC,Isometry.of_dist_eq ?_⟩
  intro x y
  exact (conjugatePointIsometry Gamma Lambda C hC hGamma hLambda).isometry.dist_eq x.val y.val

end WP.V5.Spectral.QuotientConjugacyProof
