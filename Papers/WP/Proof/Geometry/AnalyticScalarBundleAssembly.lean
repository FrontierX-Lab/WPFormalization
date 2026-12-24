import Papers.WP.Proof.Geometry.AnalyticScalarBundleGluing

noncomputable section
namespace WP.Geometry.AnalyticBundleGluing
open Bundle Set
open scoped Manifold ContDiff

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E₁ E₂ : B → Type*} [TopologicalSpace B]
  [∀ b, AddCommGroup (E₁ b)] [∀ b, Module 𝕜 (E₁ b)] [∀ b, TopologicalSpace (E₁ b)]
  [∀ b, AddCommGroup (E₂ b)] [∀ b, Module 𝕜 (E₂ b)] [∀ b, TopologicalSpace (E₂ b)]
  [TopologicalSpace (TotalSpace F E₁)] [FiberBundle F E₁] [VectorBundle 𝕜 F E₁]
  [TopologicalSpace (TotalSpace F E₂)] [FiberBundle F E₂] [VectorBundle 𝕜 F E₂]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  [ChartedSpace HB B] (IB : ModelWithCorners 𝕜 EB HB) {n : ℕ∞ω}
  [ContMDiffVectorBundle n F E₁ IB] [ContMDiffVectorBundle n F E₂ IB]
  {ι : Type*} (U : ι → Set B) (hcover : ∀ b, ∃ i, b ∈ U i) (hopen : ∀ i, IsOpen (U i))
  (e₁ : ι → Trivialization F (TotalSpace.proj : TotalSpace F E₁ → B))
  (e₂ : ι → Trivialization F (TotalSpace.proj : TotalSpace F E₂ → B))
  [∀ i, MemTrivializationAtlas (e₁ i)] [∀ i, MemTrivializationAtlas (e₂ i)]
  (hU₁ : ∀ i, U i ⊆ (e₁ i).baseSet) (hU₂ : ∀ i, U i ⊆ (e₂ i).baseSet)
  (g : ι → B → 𝕜) (hne : ∀ i b, b ∈ U i → g i b ≠ 0)
  (hg : ∀ i, ContMDiffOn IB 𝓘(𝕜) n (g i) (U i))

abbrev scalarAtlasEquiv : TotalSpace F E₁ ≃ TotalSpace F E₂ :=
  totalEquiv (F₁ := F) (F₂ := F) U hcover
    (fun i => scaledFiberEquiv (e₁ i) (e₂ i) (U i) (hU₁ i) (hU₂ i) (g i) (hne i))

abbrev scalarAtlasFiberEquiv (b : B) : E₁ b ≃L[𝕜] E₂ b :=
  fiberEquiv U hcover
    (fun i => scaledFiberEquiv (e₁ i) (e₂ i) (U i) (hU₁ i) (hU₂ i) (g i) (hne i)) b

theorem scalarAtlasEquiv_mk (b : B) (v : E₁ b) :
    scalarAtlasEquiv U hcover e₁ e₂ hU₁ hU₂ g hne (⟨b,v⟩ : TotalSpace F E₁) =
      ⟨b,scalarAtlasFiberEquiv U hcover e₁ e₂ hU₁ hU₂ g hne b v⟩ := rfl

variable (hcompat : ∀ i j b (hi : b ∈ U i) (hj : b ∈ U j),
  scaledFiberEquiv (e₁ i) (e₂ i) (U i) (hU₁ i) (hU₂ i) (g i) (hne i) b hi =
  scaledFiberEquiv (e₁ j) (e₂ j) (U j) (hU₁ j) (hU₂ j) (g j) (hne j) b hj)
include hopen hg hcompat

theorem scalarAtlasEquiv_contMDiff :
    ContMDiff (IB.prod 𝓘(𝕜,F)) (IB.prod 𝓘(𝕜,F)) n
      (scalarAtlasEquiv U hcover e₁ e₂ hU₁ hU₂ g hne) :=
  totalEquiv_contMDiff U hcover _ hcompat IB hopen
    (fun i => scaledMap_contMDiffOn (e₁ i) (e₂ i) (U i) (hU₁ i) (hU₂ i) (g i) (hne i) IB (hg i))

theorem scalarAtlasEquiv_symm_contMDiff :
    ContMDiff (IB.prod 𝓘(𝕜,F)) (IB.prod 𝓘(𝕜,F)) n
      (scalarAtlasEquiv U hcover e₁ e₂ hU₁ hU₂ g hne).symm :=
  totalEquiv_symm_contMDiff U hcover _ hcompat IB hopen
    (fun i => scaledInverse_contMDiffOn (e₁ i) (e₂ i) (U i) (hU₁ i) (hU₂ i) (g i) (hne i) IB (hg i))

/-- An actual base-preserving analytic bundle isomorphism on the original total spaces,
assembled from compatible nonzero analytic scalar coordinate maps. -/
def scalarAtlasHomeomorph : TotalSpace F E₁ ≃ₜ TotalSpace F E₂ where
  toEquiv := scalarAtlasEquiv U hcover e₁ e₂ hU₁ hU₂ g hne
  continuous_toFun := (scalarAtlasEquiv_contMDiff IB U hcover hopen e₁ e₂ hU₁ hU₂ g hne hg hcompat).continuous
  continuous_invFun := (scalarAtlasEquiv_symm_contMDiff IB U hcover hopen e₁ e₂ hU₁ hU₂ g hne hg hcompat).continuous

omit hopen hg in
theorem scalarAtlasEquiv_coordinates (i : ι) (p : TotalSpace F E₁) (hp : p.proj ∈ U i) :
    (e₂ i (scalarAtlasEquiv U hcover e₁ e₂ hU₁ hU₂ g hne p)).2 =
      g i p.proj • (e₁ i p).2 := by
  rw [scalarAtlasEquiv, totalEquiv_eq_localMap U hcover _ hcompat i p hp]
  exact scaledMap_coordinates (e₁ i) (e₂ i) (U i) (hU₁ i) (hU₂ i) (g i) (hne i) p hp

omit hopen hg in
theorem scalarAtlasEquiv_symm_coordinates (i : ι) (p : TotalSpace F E₂) (hp : p.proj ∈ U i) :
    (e₁ i ((scalarAtlasEquiv U hcover e₁ e₂ hU₁ hU₂ g hne).symm p)).2 =
      (g i p.proj)⁻¹ • (e₂ i p).2 := by
  rw [scalarAtlasEquiv, totalEquiv_symm_eq_localInverse U hcover _ hcompat i p hp]
  exact scaledInverse_coordinates (e₁ i) (e₂ i) (U i) (hU₁ i) (hU₂ i) (g i) (hne i) p hp

omit hopen hg hcompat in
theorem scalarAtlasEquiv_proj (p : TotalSpace F E₁) :
    (scalarAtlasEquiv U hcover e₁ e₂ hU₁ hU₂ g hne p).proj = p.proj := rfl

end WP.Geometry.AnalyticBundleGluing
