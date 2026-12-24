import Papers.WP.Proof.Geometry.ProjectiveBoundaryAnalytic

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Set Topology TopologicalSpace IsManifold Filter
open scoped Manifold ContDiff Topology

abbrev fourPointPatchTransition :=
  OpenGluingAnalytic.patchTransition includePatch includePatch_isOpenEmbedding

theorem fourPointPatchTransition_common (i j : Fin 3) (p : StablePatch)
    (hp : parameter p.val ≠ 0) :
    fourPointPatchTransition i j p = commonEmbedding j (commonInverse i p) := by
  apply OpenGluingAnalytic.patchTransition_apply
  calc
    includePatch i p = includePatch i (commonEmbedding i (commonInverse i p)) :=
      congrArg (includePatch i) (commonEmbedding_commonInverse i p hp).symm
    _ = _ := includePatch_overlap i j _

/-- Actual overlap maps are analytic; the quotient relation supplies their precise domains. -/
theorem fourPointPatchTransition_analytic (i j : Fin 3) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fourPointPatchTransition i j)
      (fourPointPatchTransition i j).source := by
  intro p hp
  by_cases hij : i = j
  · subst j
    have he : (fourPointPatchTransition i i : StablePatch → StablePatch) = id :=
      funext (fun q => OpenGluingAnalytic.patchTransition_apply includePatch
        includePatch_isOpenEmbedding i i q q rfl)
    rw [he]
    exact contMDiffWithinAt_id
  · obtain ⟨q, _, hqp⟩ : ∃ q ∈ (univ : Set StablePatch), includePatch j q = includePatch i p := hp.2
    have hp0 : parameter p.val ≠ 0 := by
      rcases (includePatch_eq_iff i j p q).mp hqp.symm with ⟨hij', _⟩ | ⟨z, hzp, _⟩
      · exact (hij hij').elim
      · rw [← hzp]
        exact ((normalizedSmoothHomeomorph i).symm z).property.1
    have ha := (commonEmbedding_analytic j _).comp p (commonInverse_analyticAt i p hp0)
    apply (ha.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have ho : IsOpen {q : StablePatch | parameter q.val ≠ 0} :=
      isOpen_ne.preimage (continuous_parameter.comp continuous_subtype_val)
    filter_upwards [ho.mem_nhds hp0] with q hq
    exact fourPointPatchTransition_common i j q hq

/-- The lifted local complex atlas lives on the already fixed natural quotient topology. -/
instance fourPointChartedSpace : ChartedSpace (ℂ × ℂ) FourPointTotal :=
  OpenGluingAnalytic.chartedSpace includePatch includePatch_isOpenEmbedding includePatch_cover

instance fourPointComplexAnalytic : IsManifold 𝓘(ℂ, ℂ × ℂ) ω FourPointTotal :=
  OpenGluingAnalytic.isManifold includePatch includePatch_isOpenEmbedding includePatch_cover
    fourPointPatchTransition_analytic

def fourPointChart (i : Fin 3) (c : OpenPartialHomeomorph StablePatch (ℂ × ℂ)) :
    OpenPartialHomeomorph FourPointTotal (ℂ × ℂ) :=
  OpenGluingAnalytic.liftedChart includePatch includePatch_isOpenEmbedding i c

theorem fourPointChart_mem_maximalAtlas (i : Fin 3)
    (c : OpenPartialHomeomorph StablePatch (ℂ × ℂ)) (hc : c ∈ atlas (ℂ × ℂ) StablePatch) :
    fourPointChart i c ∈ maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω FourPointTotal :=
  StructureGroupoid.subset_maximalAtlas _ ⟨i, c, hc, rfl⟩

theorem includePatch_analytic (i : Fin 3) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω (includePatch i) := by
  intro p
  let c := chartAt (ℂ × ℂ) p
  have hc : c ∈ atlas (ℂ × ℂ) StablePatch := chart_mem_atlas _ p
  have hp : p ∈ c.source := mem_chart_source _ p
  have hg := (contMDiffAt_symm_of_mem_maximalAtlas (fourPointChart_mem_maximalAtlas i c hc)
    (c.map_source hp)).comp p
      (contMDiffAt_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ hc) hp)
  apply hg.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  change includePatch i q = includePatch i (c.symm (c q))
  rw [c.left_inv hq]

def includePatchPartial (i : Fin 3) : OpenPartialHomeomorph StablePatch FourPointTotal :=
  (includePatch_isOpenEmbedding i).toOpenPartialHomeomorph (includePatch i)

theorem includePatch_symm_analyticAt (i : Fin 3) (q : FourPointTotal) (hq : q ∈ range (includePatch i)) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω (includePatchPartial i).symm q := by
  obtain ⟨p, rfl⟩ := hq
  let c := chartAt (ℂ × ℂ) p
  have hc : c ∈ atlas (ℂ × ℂ) StablePatch := chart_mem_atlas _ p
  have hp : p ∈ c.source := mem_chart_source _ p
  have hs : includePatch i p ∈ (fourPointChart i c).source := ⟨p, hp, rfl⟩
  have he : fourPointChart i c (includePatch i p) = c p :=
    c.lift_openEmbedding_apply (includePatch_isOpenEmbedding i)
  have hc' := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, ℂ × ℂ)) (n := ω)
    (StructureGroupoid.subset_maximalAtlas _ hc) (c.map_source hp)
  rw [← he] at hc'
  have hg := hc'.comp (includePatch i p)
    (contMDiffAt_of_mem_maximalAtlas (fourPointChart_mem_maximalAtlas i c hc) hs)
  apply hg.congr_of_eventuallyEq
  filter_upwards [(fourPointChart i c).open_source.mem_nhds hs] with r hr
  obtain ⟨x, hx, rfl⟩ := hr
  change (includePatchPartial i).symm (includePatch i x) = c.symm (fourPointChart i c (includePatch i x))
  rw [show fourPointChart i c (includePatch i x) = c x from
    c.lift_openEmbedding_apply (includePatch_isOpenEmbedding i)]
  rw [c.left_inv hx]
  exact (includePatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (includePatch i)

end WP.Geometry.ProjectiveNodal
