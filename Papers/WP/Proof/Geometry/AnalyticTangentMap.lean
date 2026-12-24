import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

noncomputable section
namespace WP.Geometry.AnalyticTangent
open Bundle Set
open scoped Manifold ContDiff
variable {E E' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E) ω M]
  [IsManifold 𝓘(ℂ, E') ω M']

theorem tangentMap_analyticOn {f : M → M'} {s : Set M}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E') ω f s) (hs : IsOpen s) :
    ContMDiffOn (𝓘(ℂ, E)).tangent (𝓘(ℂ, E')).tangent ω
      (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E') f) (TotalSpace.proj ⁻¹' s) := by
  have h := hf.contMDiffOn_tangentMapWithin (m := ω) (by simp) hs.uniqueMDiffOn
  apply h.congr
  intro p hp
  exact (tangentMapWithin_eq_tangentMap (hs.uniqueMDiffWithinAt hp)
    (((hf p.proj hp).contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt (by simp))).symm

theorem modelTangentSnd_analytic :
    ContMDiff (𝓘(ℂ, E)).tangent 𝓘(ℂ, E) ω
      (fun p : TangentBundle 𝓘(ℂ, E) E => p.snd) := by
  exact contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℂ, E)

theorem modelTangentMk_analytic :
    ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (𝓘(ℂ, E)).tangent ω
      (fun p : E × E => (⟨p.1,p.2⟩ : TangentBundle 𝓘(ℂ, E) E)) := by
  convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℂ, E)) (n := ω)) using 1
  rw [chartedSpaceSelf_prod]
  rfl

end WP.Geometry.AnalyticTangent
