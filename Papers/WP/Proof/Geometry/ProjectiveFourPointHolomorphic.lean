import Papers.WP.Proof.Geometry.ProjectiveFourPointAtlas

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open OnePoint Set Topology IsManifold Filter
open scoped Manifold ContDiff Topology

theorem contMDiff_of_includePatch {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (f : FourPointTotal → M)
    (hf : ∀ i, ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ω (f ∘ includePatch i)) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ω f := by
  intro p
  obtain ⟨i, q, rfl⟩ := includePatch_cover p
  have hi := includePatch_symm_analyticAt i (includePatch i q) ⟨q, rfl⟩
  have he : (includePatchPartial i).symm (includePatch i q) = q :=
    (includePatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (includePatch i)
  have hg := hf i q
  rw [← he] at hg
  have ha := hg.comp (includePatch i q) hi
  apply ha.congr_of_eventuallyEq
  filter_upwards [(includePatch_isOpenEmbedding i).isOpen_range.mem_nhds (show
    includePatch i q ∈ range (includePatch i) from ⟨q, rfl⟩)] with r hr
  exact congrArg f ((includePatch_isOpenEmbedding i).toOpenPartialHomeomorph_right_inv
    (includePatch i) hr).symm

/-- The original global proper projection is complex analytic on the same natural quotient. -/
theorem fourPointParameter_analytic : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω fourPointParameter :=
  contMDiff_of_includePatch fourPointParameter patchBase_analytic

instance stableBaseNonempty : Nonempty StableBase := ⟨⟨0, by norm_num⟩⟩

def basePatchPartial (i : Fin 3) : OpenPartialHomeomorph StableBase PLine :=
  (basePatch_isOpenEmbedding i).toOpenPartialHomeomorph (basePatch i)

theorem basePatch_symm_analyticAt (i : Fin 3) (b : PLine) (hb : b ∈ range (basePatch i)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (basePatchPartial i).symm b := by
  obtain ⟨u, rfl⟩ := hb
  apply (AnalyticOpen.contMDiffAt_intoOpen_iff stableBaseOpen (basePatchPartial i).symm
    (basePatch i u) ω).mp
  have hu : (u.val : PLine) ∈ (lineChart false).source := by
    rw [lineChart_source]
    exact ⟨u.val, rfl⟩
  have he : (boundaryPointHomeomorph i).symm (basePatch i u) = (u.val : PLine) :=
    (boundaryPointHomeomorph i).symm_apply_apply _
  have hc := contMDiffAt_of_mem_maximalAtlas (lineChart_mem_maximalAtlas false) hu
  rw [← he] at hc
  have ha := hc.comp (basePatch i u) (boundaryPointHomeomorph_symm_analytic i _)
  apply ha.congr_of_eventuallyEq
  filter_upwards [(basePatch_isOpenEmbedding i).isOpen_range.mem_nhds
    (show basePatch i u ∈ range (basePatch i) from ⟨u, rfl⟩)] with b hb
  obtain ⟨v, rfl⟩ := hb
  change ((basePatchPartial i).symm (basePatch i v)).val =
    lineChart false ((boundaryPointHomeomorph i).symm (basePatch i v))
  rw [show (basePatchPartial i).symm (basePatch i v) = v from
    (basePatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (basePatch i)]
  change v.val = lineChart false ((boundaryPointHomeomorph i).symm
    (boundaryPointHomeomorph i (v.val : PLine)))
  rw [(boundaryPointHomeomorph i).symm_apply_apply]
  exact (lineChart_pointPatch false v.val).symm

theorem patchMark_analytic (i : Fin 3) (a : Fin 4) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fun u : StableBase => patchMark i u.val u.property a) := by
  apply (AnalyticOpen.contMDiff_intoOpen_iff stablePatchOpen
    (fun u : StableBase => patchMark i u.val u.property a) ω).mp
  exact (sectionMap_complex_analytic (boundaryRelabel i a)).comp stableBase_val_analytic

/-- The same four globally separated marked sections are complex analytic. -/
theorem fourPointSection_analytic (a : Fin 4) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fourPointSection a) := by
  intro b
  obtain ⟨i, u, rfl⟩ := basePatch_cover b
  have hg := ((includePatch_analytic i).comp (patchMark_analytic i a)
    ((basePatchPartial i).symm (basePatch i u))).comp (basePatch i u)
      (basePatch_symm_analyticAt i (basePatch i u) ⟨u, rfl⟩)
  apply hg.congr_of_eventuallyEq
  filter_upwards [(basePatch_isOpenEmbedding i).isOpen_range.mem_nhds
    (show basePatch i u ∈ range (basePatch i) from ⟨u, rfl⟩)] with b hb
  obtain ⟨v, rfl⟩ := hb
  change fourPointSection a (basePatch i v) = includePatch i
    (patchMark i ((basePatchPartial i).symm (basePatch i v)).val
      ((basePatchPartial i).symm (basePatch i v)).property a)
  rw [show (basePatchPartial i).symm (basePatch i v) = v from
    (basePatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (basePatch i)]
  exact fourPointSection_basePatch a i v

end WP.Geometry.ProjectiveNodal
