import Papers.WP.Proof.Geometry.HyperplaneFubiniStudy
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

noncomputable section
namespace WP.Geometry.FubiniStudy
open WP.Geometry.ProjectiveNodal WP.Geometry.ProjectiveLineBundle
open Set Topology Bundle IsManifold
open scoped Manifold ContDiff

abbrev projectiveRealModel := 𝓘(ℝ,ℂ)

/-- The same complex atlas defines a real smooth manifold; the topology and
charted-space instance are unchanged. -/
instance projectiveRealSmooth : IsManifold projectiveRealModel ∞ PLine := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,
    Function.id_comp,preimage_id,range_id,inter_univ] using
    ((lineChart_transition_analytic i j).restrict_scalars ℝ).of_le (by simp)

lemma lineChart_real_mem_maximalAtlas (i : Bool) :
    lineChart i∈maximalAtlas projectiveRealModel ∞ PLine :=
  StructureGroupoid.subset_maximalAtlas _ ⟨i,rfl⟩

lemma pointPatch_real_smooth (i : Bool) :
    ContMDiff 𝓘(ℝ,ℂ) projectiveRealModel ∞ (pointPatch i) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (lineChart_real_mem_maximalAtlas i)
  rw [lineChart_target,contMDiffOn_univ] at h
  exact h

end WP.Geometry.FubiniStudy
