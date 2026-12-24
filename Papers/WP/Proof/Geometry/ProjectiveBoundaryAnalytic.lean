import Papers.WP.Proof.Geometry.ProjectiveSmoothAnalytic
import Papers.WP.Proof.Geometry.OpenGluingAnalytic

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set Topology IsManifold Filter
open scoped Manifold ContDiff Topology

theorem reflectSmoothBase_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω reflectSmoothBase := by
  apply (AnalyticOpen.contMDiff_intoOpen_iff smoothBaseOpen reflectSmoothBase ω).mp
  exact (contDiff_const.sub contDiff_id).contMDiff.comp smoothBase_val_analytic

theorem inverseSmoothBase_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω inverseSmoothBase := by
  apply (AnalyticOpen.contMDiff_intoOpen_iff smoothBaseOpen inverseSmoothBase ω).mp
  intro u
  exact (contDiffAt_id.inv u.property.1).contMDiffAt.comp u (smoothBase_val_analytic u)

theorem boundaryBaseHomeomorph_analytic (i : Fin 3) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (boundaryBaseHomeomorph i) := by
  fin_cases i
  · exact contMDiff_id
  · exact reflectSmoothBase_analytic
  · exact inverseSmoothBase_analytic

theorem boundaryBaseHomeomorph_symm_analytic (i : Fin 3) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (boundaryBaseHomeomorph i).symm := by
  fin_cases i
  · exact contMDiff_id
  · exact reflectSmoothBase_analytic
  · exact inverseSmoothBase_analytic

theorem normalizedSmoothHomeomorph_analytic (i : Fin 3) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (normalizedSmoothHomeomorph i) :=
  (((boundaryBaseHomeomorph_analytic i).comp contMDiff_fst).prodMk
    ((boundaryPointHomeomorph_analytic i).comp contMDiff_snd)).comp smoothTrivialization_analytic

theorem normalizedSmoothHomeomorph_symm_analytic (i : Fin 3) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω (normalizedSmoothHomeomorph i).symm :=
  smoothTrivialization_symm_analytic.comp
    (((boundaryBaseHomeomorph_symm_analytic i).comp contMDiff_fst).prodMk
      ((boundaryPointHomeomorph_symm_analytic i).comp contMDiff_snd))

theorem commonEmbedding_analytic (i : Fin 3) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, ℂ × ℂ) ω (commonEmbedding i) :=
  smoothInclusion_analytic.comp (normalizedSmoothHomeomorph_symm_analytic i)

instance stablePatchNonempty : Nonempty StablePatch := ⟨patchMark 0 0 (by norm_num) 0⟩
instance smoothPatchNonempty : Nonempty SmoothPatch :=
  ⟨⟨sectionMap 0 2, by norm_num⟩⟩

def smoothInclusionPartial : OpenPartialHomeomorph SmoothPatch StablePatch :=
  smoothInclusion_isOpenEmbedding.toOpenPartialHomeomorph smoothInclusion

theorem smoothInclusion_symm_analyticAt (p : StablePatch) (hp : parameter p.val ≠ 0) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ω smoothInclusionPartial.symm p := by
  have hp' : p ∈ range smoothInclusion := by rwa [smoothInclusion_range]
  apply (AnalyticOpen.contMDiffAt_intoOpen_iff smoothPatchOpen smoothInclusionPartial.symm p ω).mp
  apply (stablePatch_val_analytic p).congr_of_eventuallyEq
  filter_upwards [smoothInclusion_isOpenEmbedding.isOpen_range.mem_nhds hp'] with q hq
  exact congrArg (fun r : StablePatch => r.val)
    (smoothInclusion_isOpenEmbedding.toOpenPartialHomeomorph_right_inv smoothInclusion hq)

def commonInverse (i : Fin 3) (p : StablePatch) : CommonSmooth :=
  normalizedSmoothHomeomorph i (smoothInclusionPartial.symm p)

theorem commonInverse_commonEmbedding (i : Fin 3) (z : CommonSmooth) :
    commonInverse i (commonEmbedding i z) = z := by
  change normalizedSmoothHomeomorph i (smoothInclusionPartial.symm
    (smoothInclusion ((normalizedSmoothHomeomorph i).symm z))) = z
  rw [show smoothInclusionPartial.symm (smoothInclusion ((normalizedSmoothHomeomorph i).symm z)) =
      (normalizedSmoothHomeomorph i).symm z from
    smoothInclusion_isOpenEmbedding.toOpenPartialHomeomorph_left_inv smoothInclusion]
  exact (normalizedSmoothHomeomorph i).apply_symm_apply z

theorem commonEmbedding_commonInverse (i : Fin 3) (p : StablePatch) (hp : parameter p.val ≠ 0) :
    commonEmbedding i (commonInverse i p) = p := by
  change smoothInclusion ((normalizedSmoothHomeomorph i).symm
    (normalizedSmoothHomeomorph i (smoothInclusionPartial.symm p))) = p
  rw [(normalizedSmoothHomeomorph i).symm_apply_apply]
  apply smoothInclusion_isOpenEmbedding.toOpenPartialHomeomorph_right_inv smoothInclusion
  rwa [smoothInclusion_range]

theorem commonInverse_analyticAt (i : Fin 3) (p : StablePatch) (hp : parameter p.val ≠ 0) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (commonInverse i) p :=
  (normalizedSmoothHomeomorph_analytic i _).comp p (smoothInclusion_symm_analyticAt p hp)

theorem patchBase_analytic (i : Fin 3) : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ω (patchBase i) :=
  (boundaryPointHomeomorph_analytic i).comp
    (coe_complex_analytic.comp (parameter_complex_analytic.comp stablePatch_val_analytic))

theorem basePatch_analytic (i : Fin 3) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (basePatch i) :=
  (boundaryPointHomeomorph_analytic i).comp (coe_complex_analytic.comp stableBase_val_analytic)

end WP.Geometry.ProjectiveNodal
