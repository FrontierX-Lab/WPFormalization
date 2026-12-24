import Papers.WP.Proof.Geometry.ProjectiveFourPointDifferential
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open OnePoint Set Topology IsManifold Filter TopologicalSpace
open scoped Manifold ContDiff Topology

def fixedStableChart (k : Fin 3) : OpenPartialHomeomorph StablePatch (ℂ × ℂ) :=
  (totalChart k).subtypeRestr (s := stablePatchOpen) ⟨centralPatch node⟩

theorem fixedStableChart_maximal (k : Fin 3) :
    fixedStableChart k ∈ maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω StablePatch :=
  StructureGroupoid.subtypeRestr_mem_maximalAtlas (G := contDiffGroupoid ω 𝓘(ℂ, ℂ × ℂ))
    (s := stablePatchOpen) (show totalChart k ∈ atlas (ℂ × ℂ) Total from ⟨k,rfl⟩) ⟨centralPatch node⟩

def fixedGlobalChart (i k : Fin 3) : OpenPartialHomeomorph FourPointTotal (ℂ × ℂ) :=
  (includePatchPartial i).symm.trans (fixedStableChart k)

theorem includePatchPartial_mdiff (i : Fin 3) :
    (includePatchPartial i).MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) := by
  constructor
  · exact (includePatch_analytic i).contMDiffOn.mdifferentiableOn (by simp)
  · intro p hp
    have hpr : p ∈ range (includePatch i) := by simpa [includePatchPartial] using hp
    exact (includePatch_symm_analyticAt i p hpr).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt

theorem fixedStableChart_mdiff (k : Fin 3) :
    (fixedStableChart k).MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas (fixedStableChart_maximal k)).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas (fixedStableChart_maximal k)).mdifferentiableOn (by simp)⟩

theorem fixedGlobalChart_mdiff (i k : Fin 3) :
    (fixedGlobalChart i k).MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) :=
  (includePatchPartial_mdiff i).symm.trans (fixedStableChart_mdiff k)

theorem fixedGlobalChart_analyticOn (i k : Fin 3) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω
      (fixedGlobalChart i k) (fixedGlobalChart i k).source := by
  intro p hp
  have hs : p ∈ range (includePatch i) := by simpa [includePatchPartial] using hp.1
  have hm : (includePatchPartial i).symm p ∈ (fixedStableChart k).source := hp.2
  exact ((contMDiffAt_of_mem_maximalAtlas (fixedStableChart_maximal k) hm).comp p
    (includePatch_symm_analyticAt i p hs)).contMDiffWithinAt

theorem fixedGlobalChart_symm_analyticOn (i k : Fin 3) :
    ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω
      (fixedGlobalChart i k).symm (fixedGlobalChart i k).target := by
  intro z hz
  exact ((includePatch_analytic i _).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas (fixedStableChart_maximal k) hz.1)).contMDiffWithinAt

theorem fixedGlobalChart_maximal (i k : Fin 3) :
    fixedGlobalChart i k ∈ maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω FourPointTotal :=
  (fixedGlobalChart i k).mem_maximalAtlas_of_contMDiffOn
    (fixedGlobalChart_analyticOn i k) (fixedGlobalChart_symm_analyticOn i k)

theorem fixedGlobalChart_include (i k : Fin 3) (p : StablePatch) :
    fixedGlobalChart i k (includePatch i p) = totalChart k p.val := by
  change totalChart k ((includePatchPartial i).symm (includePatch i p)).val = _
  rw [show (includePatchPartial i).symm (includePatch i p) = p from
    (includePatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (includePatch i)]

def markChartIndex : Fin 4 → Fin 3 := ![1,2,0,0]
def markChartCoordinates : Fin 4 → ℂ → (ℂ × ℂ) :=
  ![fun u => (u,0), fun u => (u,0), fun u => (1,u), fun u => (u,1)]

theorem section_in_fixed_chart (a : Fin 4) (u : ℂ) :
    sectionMap a u = parametrization (markChartIndex a) (markChartCoordinates a u) := by
  fin_cases a
  · exact section_zero_coordinates u
  · exact section_one_coordinates u
  · exact section_two_coordinates u
  · exact section_three_coordinates u

theorem marked_global_chart_source (a : Fin 4) (i : Fin 3) (u : StableBase) :
    fourPointSection a (basePatch i u) ∈
      (fixedGlobalChart i (markChartIndex (boundaryRelabel i a))).source := by
  rw [fourPointSection_basePatch]
  constructor
  · exact ⟨patchMark i u.val u.property a, mem_univ _, rfl⟩
  · change (includePatchPartial i).symm (includePatch i (patchMark i u.val u.property a)) ∈
      (fixedStableChart (markChartIndex (boundaryRelabel i a))).source
    rw [show (includePatchPartial i).symm (includePatch i (patchMark i u.val u.property a)) =
      patchMark i u.val u.property a from
      (includePatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (includePatch i)]
    rw [fixedStableChart, OpenPartialHomeomorph.subtypeRestr_source]
    change sectionMap (boundaryRelabel i a) u.val ∈
      (totalChart (markChartIndex (boundaryRelabel i a))).source
    rw [section_in_fixed_chart, totalChart_source]
    exact ⟨_,rfl⟩

theorem marked_global_chart_coordinates (a : Fin 4) (i : Fin 3) (u : StableBase) :
    fixedGlobalChart i (markChartIndex (boundaryRelabel i a)) (fourPointSection a (basePatch i u)) =
      markChartCoordinates (boundaryRelabel i a) u.val := by
  rw [fourPointSection_basePatch, fixedGlobalChart_include]
  change totalChart (markChartIndex (boundaryRelabel i a)) (sectionMap (boundaryRelabel i a) u.val) = _
  rw [section_in_fixed_chart, totalChart_parametrization]

def baseScalarChart (i : Fin 3) : OpenPartialHomeomorph PLine ℂ :=
  (basePatchPartial i).symm.trans (stableBaseOpen.openPartialHomeomorphSubtypeCoe ⟨⟨0, by norm_num [stableBaseOpen]⟩⟩)

theorem baseScalarChart_source (i : Fin 3) : (baseScalarChart i).source = range (basePatch i) := by
  ext b
  constructor
  · intro hb
    have h : b ∈ (basePatchPartial i).target := hb.1
    simpa [basePatchPartial] using h
  · intro hb
    constructor
    · change b ∈ (basePatchPartial i).target
      simpa [basePatchPartial] using hb
    · exact mem_univ _

theorem baseScalarChart_basePatch (i : Fin 3) (u : StableBase) : baseScalarChart i (basePatch i u) = u.val := by
  change ((basePatchPartial i).symm (basePatch i u)).val = _
  rw [show (basePatchPartial i).symm (basePatch i u) = u from
    (basePatch_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv (basePatch i)]

theorem baseScalarChart_analyticOn (i : Fin 3) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (baseScalarChart i) (baseScalarChart i).source := by
  intro b hb
  have hs : b ∈ range (basePatch i) := by rwa [baseScalarChart_source] at hb
  exact ((stableBase_val_analytic _).comp b (basePatch_symm_analyticAt i b hs)).contMDiffWithinAt

theorem baseScalarChart_symm_formula (i : Fin 3) (u : ℂ) (hu : u ∈ (baseScalarChart i).target) :
    (baseScalarChart i).symm u = boundaryPointHomeomorph i (u : PLine) := by
  change boundaryPointHomeomorph i
    (((stableBaseOpen.openPartialHomeomorphSubtypeCoe ⟨⟨0, by norm_num [stableBaseOpen]⟩⟩).symm u).val : PLine) = _
  have he : ((stableBaseOpen.openPartialHomeomorphSubtypeCoe ⟨⟨0, by norm_num [stableBaseOpen]⟩⟩).symm u).val = u :=
    (stableBaseOpen.openPartialHomeomorphSubtypeCoe ⟨⟨0, by norm_num [stableBaseOpen]⟩⟩).right_inv hu.1
  rw [he]

theorem baseScalarChart_symm_analyticOn (i : Fin 3) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (baseScalarChart i).symm (baseScalarChart i).target :=
  ((boundaryPointHomeomorph_analytic i).comp coe_complex_analytic).contMDiffOn.congr
    (fun u hu => baseScalarChart_symm_formula i u hu)

theorem baseScalarChart_mdiff (i : Fin 3) :
    (baseScalarChart i).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
  ⟨(baseScalarChart_analyticOn i).mdifferentiableOn (by simp),
    (baseScalarChart_symm_analyticOn i).mdifferentiableOn (by simp)⟩

theorem baseScalarChart_maximal (i : Fin 3) : baseScalarChart i ∈ maximalAtlas 𝓘(ℂ) ω PLine :=
  (baseScalarChart i).mem_maximalAtlas_of_contMDiffOn
    (baseScalarChart_analyticOn i) (baseScalarChart_symm_analyticOn i)

end WP.Geometry.ProjectiveNodal
