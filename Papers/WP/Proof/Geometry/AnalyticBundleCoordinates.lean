import Papers.WP.Proof.Geometry.AnalyticBundleGluing

noncomputable section
namespace WP.Geometry.AnalyticBundleGluing
open Bundle Set
open scoped Manifold ContDiff

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ : B → Type*} [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [∀ b, AddCommGroup (E₁ b)] [∀ b, Module 𝕜 (E₁ b)] [∀ b, TopologicalSpace (E₁ b)]
  [∀ b, AddCommGroup (E₂ b)] [∀ b, Module 𝕜 (E₂ b)] [∀ b, TopologicalSpace (E₂ b)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  [ChartedSpace HB B] (IB : ModelWithCorners 𝕜 EB HB) {n : ℕ∞ω}
  [ContMDiffVectorBundle n F₁ E₁ IB] [ContMDiffVectorBundle n F₂ E₂ IB]

/-- A base-preserving map is analytic whenever its matrix in actual bundle charts is analytic.
No topology is transported or redefined by this criterion. -/
theorem contMDiffOn_of_coordinates
    (e₁ : Trivialization F₁ (TotalSpace.proj : TotalSpace F₁ E₁ → B))
    (e₂ : Trivialization F₂ (TotalSpace.proj : TotalSpace F₂ E₂ → B))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂]
    (U : Set B) (hU₁ : U ⊆ e₁.baseSet) (hU₂ : U ⊆ e₂.baseSet)
    (f : TotalSpace F₁ E₁ → TotalSpace F₂ E₂)
    (hproj : ∀ p, p.proj ∈ U → (f p).proj = p.proj)
    (T : B → F₁ →L[𝕜] F₂) (hT : ContMDiffOn IB 𝓘(𝕜,F₁ →L[𝕜] F₂) n T U)
    (hcoord : ∀ p, p.proj ∈ U → (e₂ (f p)).2 = T p.proj (e₁ p).2) :
    ContMDiffOn (IB.prod 𝓘(𝕜,F₁)) (IB.prod 𝓘(𝕜,F₂)) n f {p | p.proj ∈ U} := by
  apply (e₂.contMDiffOn_iff ?_).mpr
  · refine ⟨(contMDiff_proj (F := F₁) (IB := IB) E₁).contMDiffOn.congr hproj, ?_⟩
    have hcoeff := hT.comp (contMDiff_proj (F := F₁) (IB := IB) E₁).contMDiffOn (fun _ h => h)
    have hv : ContMDiffOn (IB.prod 𝓘(𝕜,F₁)) 𝓘(𝕜,F₁) n
        (fun p : TotalSpace F₁ E₁ => (e₁ p).2) {p | p.proj ∈ U} :=
      fun p hp => ((e₁.contMDiffOn (IB := IB) (n := n)).mono
        (fun q hq => e₁.mem_source.mpr (hU₁ hq)) p hp).snd
    exact (hcoeff.clm_apply hv).congr hcoord
  · intro p hp
    apply e₂.mem_source.mpr
    rw [hproj p hp]
    exact hU₂ hp

end WP.Geometry.AnalyticBundleGluing
