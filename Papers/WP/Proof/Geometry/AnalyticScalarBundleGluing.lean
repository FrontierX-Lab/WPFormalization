import Papers.WP.Proof.Geometry.AnalyticBundleCoordinates
import Mathlib.Geometry.Manifold.Algebra.SMul

noncomputable section
namespace WP.Geometry.AnalyticBundleGluing
open Bundle Set
open scoped Manifold ContDiff
attribute [local instance] Classical.propDecidable

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

def scalarModelEquiv (c : 𝕜) (hc : c ≠ 0) : F ≃L[𝕜] F :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)

theorem scalarModelEquiv_apply (c : 𝕜) (hc : c ≠ 0) (v : F) :
    scalarModelEquiv (F := F) c hc v = c • v := rfl

theorem scalarModelEquiv_symm_apply (c : 𝕜) (hc : c ≠ 0) (v : F) :
    (scalarModelEquiv (F := F) c hc).symm v = c⁻¹ • v := rfl

variable {E₁ E₂ : B → Type*} [TopologicalSpace B]
  [∀ b, AddCommGroup (E₁ b)] [∀ b, Module 𝕜 (E₁ b)] [∀ b, TopologicalSpace (E₁ b)]
  [∀ b, AddCommGroup (E₂ b)] [∀ b, Module 𝕜 (E₂ b)] [∀ b, TopologicalSpace (E₂ b)]
  [TopologicalSpace (TotalSpace F E₁)] [FiberBundle F E₁] [VectorBundle 𝕜 F E₁]
  [TopologicalSpace (TotalSpace F E₂)] [FiberBundle F E₂] [VectorBundle 𝕜 F E₂]
  (e₁ : Trivialization F (TotalSpace.proj : TotalSpace F E₁ → B))
  (e₂ : Trivialization F (TotalSpace.proj : TotalSpace F E₂ → B))
  [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂]
  (U : Set B) (hU₁ : U ⊆ e₁.baseSet) (hU₂ : U ⊆ e₂.baseSet)
  (g : B → 𝕜) (hne : ∀ b ∈ U, g b ≠ 0)

/-- Explicit fiber equivalence: source chart, nonzero scalar multiplication, target inverse chart. -/
def scaledFiberEquiv (b : B) (hb : b ∈ U) : E₁ b ≃L[𝕜] E₂ b :=
  ((e₁.continuousLinearEquivAt 𝕜 b (hU₁ hb)).trans
    (scalarModelEquiv (g b) (hne b hb))).trans
    (e₂.continuousLinearEquivAt 𝕜 b (hU₂ hb)).symm

def scaledMap (p : TotalSpace F E₁) : TotalSpace F E₂ :=
  ⟨p.proj, if h : p.proj ∈ U then scaledFiberEquiv e₁ e₂ U hU₁ hU₂ g hne p.proj h p.snd else 0⟩

def scaledInverse (p : TotalSpace F E₂) : TotalSpace F E₁ :=
  ⟨p.proj, if h : p.proj ∈ U then (scaledFiberEquiv e₁ e₂ U hU₁ hU₂ g hne p.proj h).symm p.snd else 0⟩

theorem scaledMap_coordinates (p : TotalSpace F E₁) (hp : p.proj ∈ U) :
    (e₂ (scaledMap e₁ e₂ U hU₁ hU₂ g hne p)).2 = g p.proj • (e₁ p).2 := by
  rw [scaledMap, dite_eq_left hp]
  change (e₂ ⟨p.proj,(e₂.continuousLinearEquivAt 𝕜 p.proj (hU₂ hp)).symm
    (g p.proj • (e₁.continuousLinearEquivAt 𝕜 p.proj (hU₁ hp)) p.snd)⟩).2 = _
  exact (e₂.continuousLinearEquivAt 𝕜 p.proj (hU₂ hp)).apply_symm_apply _

theorem scaledInverse_coordinates (p : TotalSpace F E₂) (hp : p.proj ∈ U) :
    (e₁ (scaledInverse e₁ e₂ U hU₁ hU₂ g hne p)).2 = (g p.proj)⁻¹ • (e₂ p).2 := by
  rw [scaledInverse, dite_eq_left hp]
  change (e₁ ⟨p.proj,(e₁.continuousLinearEquivAt 𝕜 p.proj (hU₁ hp)).symm
    ((g p.proj)⁻¹ • (e₂.continuousLinearEquivAt 𝕜 p.proj (hU₂ hp)) p.snd)⟩).2 = _
  exact (e₁.continuousLinearEquivAt 𝕜 p.proj (hU₁ hp)).apply_symm_apply _

section Analytic
variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  [ChartedSpace HB B] (IB : ModelWithCorners 𝕜 EB HB) {n : ℕ∞ω}
  [ContMDiffVectorBundle n F E₁ IB] [ContMDiffVectorBundle n F E₂ IB]

theorem scaledMap_contMDiffOn (hg : ContMDiffOn IB 𝓘(𝕜) n g U) :
    ContMDiffOn (IB.prod 𝓘(𝕜,F)) (IB.prod 𝓘(𝕜,F)) n
      (scaledMap e₁ e₂ U hU₁ hU₂ g hne) {p | p.proj ∈ U} := by
  apply contMDiffOn_of_coordinates IB e₁ e₂ U hU₁ hU₂
    (scaledMap e₁ e₂ U hU₁ hU₂ g hne) (fun _ _ => rfl)
    (fun b => g b • ContinuousLinearMap.id 𝕜 F) (hg.smul contMDiffOn_const)
  exact scaledMap_coordinates e₁ e₂ U hU₁ hU₂ g hne

theorem scaledInverse_contMDiffOn (hg : ContMDiffOn IB 𝓘(𝕜) n g U) :
    ContMDiffOn (IB.prod 𝓘(𝕜,F)) (IB.prod 𝓘(𝕜,F)) n
      (scaledInverse e₁ e₂ U hU₁ hU₂ g hne) {p | p.proj ∈ U} := by
  have hi : ContMDiffOn IB 𝓘(𝕜) n (fun b => (g b)⁻¹) U := fun b hb =>
    (contDiffAt_inv 𝕜 (hne b hb)).contMDiffAt.comp_contMDiffWithinAt b (hg b hb)
  apply contMDiffOn_of_coordinates IB e₂ e₁ U hU₂ hU₁
    (scaledInverse e₁ e₂ U hU₁ hU₂ g hne) (fun _ _ => rfl)
    (fun b => (g b)⁻¹ • ContinuousLinearMap.id 𝕜 F) (hi.smul contMDiffOn_const)
  exact scaledInverse_coordinates e₁ e₂ U hU₁ hU₂ g hne

end Analytic
end WP.Geometry.AnalyticBundleGluing
