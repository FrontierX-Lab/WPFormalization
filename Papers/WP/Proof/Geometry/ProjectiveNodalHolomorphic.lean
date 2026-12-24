import Papers.WP.Proof.Geometry.ProjectiveNodalAtlas
import Papers.WP.Proof.Geometry.ProjectiveNodalMarks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Set Topology IsManifold Filter
open scoped Manifold ContDiff Topology

theorem totalChart_mem_maximalAtlas (i : Fin 3) :
    totalChart i ∈ maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω Total :=
  StructureGroupoid.subset_maximalAtlas _ ⟨i, rfl⟩

theorem parametrization_analytic (i : Fin 3) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω (parametrization i) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (totalChart_mem_maximalAtlas i)
  rw [totalChart_target, contMDiffOn_univ] at h
  exact h

theorem parameter_in_all_coordinates (i : Fin 3) :
    ContDiff ℂ ω (parameter ∘ parametrization i) := by
  fin_cases i
  · exact contDiff_fst.mul contDiff_snd
  · exact contDiff_fst
  · exact contDiff_fst

/-- The original parameter map is globally complex analytic, including both infinity sections. -/
theorem parameter_complex_analytic : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω parameter := by
  intro p
  obtain ⟨i, hi⟩ := exists_totalChart p
  have hc := contMDiffAt_of_mem_maximalAtlas (totalChart_mem_maximalAtlas i) hi
  have hg := ((parameter_in_all_coordinates i).contMDiff (totalChart i p)).comp p hc
  apply hg.congr_of_eventuallyEq
  filter_upwards [(totalChart i).open_source.mem_nhds hi] with q hq
  exact congrArg parameter ((totalChart i).left_inv hq).symm

theorem section_zero_coordinates (t : ℂ) : sectionMap 0 t = parametrization 1 (t, 0) := by
  apply Subtype.ext
  simp [sectionMap, mark, parametrization, leftInfinity, OnePointMobiusTopology.reciprocal_zero]

theorem section_one_coordinates (t : ℂ) : sectionMap 1 t = parametrization 2 (t, 0) := by
  apply Subtype.ext
  change (t, (((0 : ℂ) : PLine), OnePoint.infty)) = (rightInfinity (t, 0)).val
  simp

theorem section_two_coordinates (t : ℂ) : sectionMap 2 t = parametrization 0 (1, t) := by
  apply Subtype.ext
  simp [sectionMap, mark, parametrization, affineTotal]

theorem section_three_coordinates (t : ℂ) : sectionMap 3 t = parametrization 0 (t, 1) := by
  apply Subtype.ext
  simp [sectionMap, mark, parametrization, affineTotal]

theorem sectionMap_complex_analytic (i : Fin 4) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (sectionMap i) := by
  fin_cases i
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (sectionMap 0)
    have he : sectionMap 0 = parametrization 1 ∘ (fun t : ℂ => (t, 0)) :=
      funext section_zero_coordinates
    rw [he]
    exact (parametrization_analytic 1).comp (contDiff_id.prodMk contDiff_const).contMDiff
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (sectionMap 1)
    have he : sectionMap 1 = parametrization 2 ∘ (fun t : ℂ => (t, 0)) :=
      funext section_one_coordinates
    rw [he]
    exact (parametrization_analytic 2).comp (contDiff_id.prodMk contDiff_const).contMDiff
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (sectionMap 2)
    have he : sectionMap 2 = parametrization 0 ∘ (fun t : ℂ => (1, t)) :=
      funext section_two_coordinates
    rw [he]
    exact (parametrization_analytic 0).comp (contDiff_const.prodMk contDiff_id).contMDiff
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (sectionMap 3)
    have he : sectionMap 3 = parametrization 0 ∘ (fun t : ℂ => (t, 1)) :=
      funext section_three_coordinates
    rw [he]
    exact (parametrization_analytic 0).comp (contDiff_id.prodMk contDiff_const).contMDiff

instance totalMeasurableSpace : MeasurableSpace Total := borel Total
instance totalBorelSpace : BorelSpace Total := ⟨rfl⟩

theorem parameter_measurable : Measurable parameter := continuous_parameter.measurable
theorem sectionMap_measurable (i : Fin 4) : Measurable (sectionMap i) :=
  (continuous_sectionMap i).measurable

end WP.Geometry.ProjectiveNodal
