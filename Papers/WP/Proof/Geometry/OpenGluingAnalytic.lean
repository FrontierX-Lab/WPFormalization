import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace WP.Geometry.OpenGluingAnalytic

open Set Topology TopologicalSpace IsManifold Filter
open scoped Manifold ContDiff Topology

variable {J X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X] [Nonempty X]
  (e : J → X → Y) (he : ∀ i, IsOpenEmbedding (e i))
  (hcover : ∀ y, ∃ i x, e i x = y)

def liftedChart (i : J) (c : OpenPartialHomeomorph X E) : OpenPartialHomeomorph Y E :=
  c.lift_openEmbedding (he i)

omit [NormedSpace ℂ E] [Nonempty X] in
theorem chart_cover (hcover : ∀ y, ∃ i x, e i x = y) (y : Y) :
    ∃ i c, c ∈ atlas E X ∧ y ∈ (liftedChart e he i c).source := by
  obtain ⟨i, x, rfl⟩ := hcover y
  exact ⟨i, chartAt E x, chart_mem_atlas E x, ⟨x, mem_chart_source E x, rfl⟩⟩

/-- Charts are lifted by the actual given open embeddings, keeping the topology of Y. -/
@[instance_reducible] def chartedSpace : ChartedSpace E Y where
  atlas := {c | ∃ i d, d ∈ atlas E X ∧ c = liftedChart e he i d}
  chartAt y := liftedChart e he (Classical.choose (chart_cover e he hcover y))
    (Classical.choose (Classical.choose_spec (chart_cover e he hcover y)))
  mem_chart_source y := (Classical.choose_spec
    (Classical.choose_spec (chart_cover e he hcover y))).2
  chart_mem_atlas y := ⟨_, _, (Classical.choose_spec
    (Classical.choose_spec (chart_cover e he hcover y))).1, rfl⟩

def patchTransition (i j : J) : OpenPartialHomeomorph X X :=
  ((he i).toOpenPartialHomeomorph (e i)).trans
    ((he j).toOpenPartialHomeomorph (e j)).symm

theorem patchTransition_apply (i j : J) (x y : X) (h : e i x = e j y) :
    patchTransition e he i j x = y := by
  change ((he j).toOpenPartialHomeomorph (e j)).symm (e i x) = y
  rw [h]
  exact (he j).toOpenPartialHomeomorph_left_inv (e j)

theorem patchTransition_mem (i j : J) (x y : X) (h : e i x = e j y) :
    x ∈ (patchTransition e he i j).source := by
  exact ⟨mem_univ _, ⟨y, mem_univ _, h.symm⟩⟩

theorem isManifold [IsManifold 𝓘(ℂ, E) ω X]
    (htrans : ∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (patchTransition e he i j) (patchTransition e he i j).source) :
    letI : ChartedSpace E Y := chartedSpace e he hcover
    IsManifold 𝓘(ℂ, E) ω Y := by
  let : ChartedSpace E Y := chartedSpace e he hcover
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, c, hc, rfl⟩ ⟨j, d, hd, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  intro z hz
  have hcz : z ∈ c.target := hz.1
  obtain ⟨y, hy, hey⟩ : ∃ y ∈ d.source, e j y = e i (c.symm z) := hz.2
  have htmem := patchTransition_mem e he i j (c.symm z) y hey.symm
  have htval := patchTransition_apply e he i j (c.symm z) y hey.symm
  have hca := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ω)
    (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, E)) hc) hcz
  have hta := (htrans i j).contMDiffAt ((patchTransition e he i j).open_source.mem_nhds htmem)
  have hda := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ω)
    (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, E)) hd) hy
  rw [← htval] at hda
  have ha := (hda.comp z (hta.comp z hca)).contDiffAt
  apply (ha.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [((liftedChart e he i c).symm.trans (liftedChart e he j d)).open_source.mem_nhds hz]
    with w hw
  obtain ⟨v, hv, hev⟩ : ∃ v ∈ d.source, e j v = e i (c.symm w) := hw.2
  change (liftedChart e he j d) (e i (c.symm w)) = d (patchTransition e he i j (c.symm w))
  rw [patchTransition_apply e he i j (c.symm w) v hev.symm, ← hev]
  exact d.lift_openEmbedding_apply (he j)

end WP.Geometry.OpenGluingAnalytic
