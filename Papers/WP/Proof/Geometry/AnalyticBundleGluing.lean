import Mathlib.Geometry.Manifold.VectorBundle.Basic

noncomputable section
namespace WP.Geometry.AnalyticBundleGluing

open Bundle Set Topology
open scoped Manifold ContDiff
attribute [local instance] Classical.propDecidable

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ : B → Type*}
  [∀ b, AddCommGroup (E₁ b)] [∀ b, Module 𝕜 (E₁ b)] [∀ b, TopologicalSpace (E₁ b)]
  [∀ b, AddCommGroup (E₂ b)] [∀ b, Module 𝕜 (E₂ b)] [∀ b, TopologicalSpace (E₂ b)]
  {ι : Type*} (U : ι → Set B) (hcover : ∀ b, ∃ i, b ∈ U i)
  (L : (i : ι) → (b : B) → b ∈ U i → (E₁ b ≃L[𝕜] E₂ b))

def indexAt (b : B) : ι := Classical.choose (hcover b)

theorem indexAt_mem (b : B) : b ∈ U (indexAt U hcover b) := Classical.choose_spec (hcover b)

/-- A fiber equivalence chosen from the actual covering local equivalences. -/
def fiberEquiv (b : B) : E₁ b ≃L[𝕜] E₂ b :=
  L (indexAt U hcover b) b (indexAt_mem U hcover b)

/-- Only an irrelevant zero extension outside the local domain; no regularity there is used. -/
def localMap (i : ι) (p : TotalSpace F₁ E₁) : TotalSpace F₂ E₂ :=
  ⟨p.proj, if h : p.proj ∈ U i then L i p.proj h p.snd else 0⟩

def localInverse (i : ι) (p : TotalSpace F₂ E₂) : TotalSpace F₁ E₁ :=
  ⟨p.proj, if h : p.proj ∈ U i then (L i p.proj h).symm p.snd else 0⟩

def totalEquiv : TotalSpace F₁ E₁ ≃ TotalSpace F₂ E₂ where
  toFun p := ⟨p.proj, fiberEquiv U hcover L p.proj p.snd⟩
  invFun p := ⟨p.proj, (fiberEquiv U hcover L p.proj).symm p.snd⟩
  left_inv p := by
    rcases p with ⟨b,v⟩
    exact congrArg (TotalSpace.mk b) ((fiberEquiv U hcover L b).symm_apply_apply v)
  right_inv p := by
    rcases p with ⟨b,v⟩
    exact congrArg (TotalSpace.mk b) ((fiberEquiv U hcover L b).apply_symm_apply v)

theorem totalEquiv_proj (p : TotalSpace F₁ E₁) :
    (totalEquiv (F₁ := F₁) (F₂ := F₂) U hcover L p).proj = p.proj := rfl

theorem totalEquiv_symm_proj (p : TotalSpace F₂ E₂) :
    ((totalEquiv (F₁ := F₁) (F₂ := F₂) U hcover L).symm p).proj = p.proj := rfl

variable (hcompat : ∀ i j b (hi : b ∈ U i) (hj : b ∈ U j), L i b hi = L j b hj)
include hcompat

/-- Overlap compatibility makes the chosen fiber map independent of the chosen patch. -/
theorem fiberEquiv_eq (i : ι) (b : B) (hb : b ∈ U i) :
    fiberEquiv U hcover L b = L i b hb :=
  hcompat _ i b _ hb

theorem totalEquiv_eq_localMap (i : ι) (p : TotalSpace F₁ E₁) (hp : p.proj ∈ U i) :
    totalEquiv (F₁ := F₁) (F₂ := F₂) U hcover L p = localMap (F₁ := F₁) (F₂ := F₂) U L i p := by
  classical
  change (⟨p.proj,fiberEquiv U hcover L p.proj p.snd⟩ : TotalSpace F₂ E₂) = _
  rw [fiberEquiv_eq U hcover L hcompat i p.proj hp]
  simp only [localMap, dite_eq_left hp]

theorem totalEquiv_symm_eq_localInverse (i : ι) (p : TotalSpace F₂ E₂) (hp : p.proj ∈ U i) :
    (totalEquiv (F₁ := F₁) (F₂ := F₂) U hcover L).symm p = localInverse (F₁ := F₁) (F₂ := F₂) U L i p := by
  classical
  change (⟨p.proj,(fiberEquiv U hcover L p.proj).symm p.snd⟩ : TotalSpace F₁ E₁) = _
  rw [fiberEquiv_eq U hcover L hcompat i p.proj hp]
  simp only [localInverse, dite_eq_left hp]

section Analytic

variable [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  [ChartedSpace HB B] (IB : ModelWithCorners 𝕜 EB HB) {n : ℕ∞ω}
  (hopen : ∀ i, IsOpen (U i))
include hopen

theorem totalEquiv_contMDiff
    (hlocal : ∀ i, ContMDiffOn (IB.prod 𝓘(𝕜,F₁)) (IB.prod 𝓘(𝕜,F₂)) n
      (localMap (F₁ := F₁) (F₂ := F₂) U L i) {p | p.proj ∈ U i}) :
    ContMDiff (IB.prod 𝓘(𝕜,F₁)) (IB.prod 𝓘(𝕜,F₂)) n (totalEquiv (F₁ := F₁) (F₂ := F₂) U hcover L) := by
  apply contMDiff_of_locally_contMDiffOn
  intro p
  obtain ⟨i,hi⟩ := hcover p.proj
  refine ⟨{q | q.proj ∈ U i}, (hopen i).preimage (FiberBundle.continuous_proj F₁ E₁), hi, ?_⟩
  exact (hlocal i).congr (fun q hq => totalEquiv_eq_localMap U hcover L hcompat i q hq)

theorem totalEquiv_symm_contMDiff
    (hlocal : ∀ i, ContMDiffOn (IB.prod 𝓘(𝕜,F₂)) (IB.prod 𝓘(𝕜,F₁)) n
      (localInverse (F₁ := F₁) (F₂ := F₂) U L i) {p | p.proj ∈ U i}) :
    ContMDiff (IB.prod 𝓘(𝕜,F₂)) (IB.prod 𝓘(𝕜,F₁)) n (totalEquiv (F₁ := F₁) (F₂ := F₂) U hcover L).symm := by
  apply contMDiff_of_locally_contMDiffOn
  intro p
  obtain ⟨i,hi⟩ := hcover p.proj
  refine ⟨{q | q.proj ∈ U i}, (hopen i).preimage (FiberBundle.continuous_proj F₂ E₂), hi, ?_⟩
  exact (hlocal i).congr (fun q hq => totalEquiv_symm_eq_localInverse U hcover L hcompat i q hq)

/-- The global homeomorphism on the already existing total-space topologies. -/
def totalHomeomorph
    (hf : ∀ i, ContMDiffOn (IB.prod 𝓘(𝕜,F₁)) (IB.prod 𝓘(𝕜,F₂)) n
      (localMap (F₁ := F₁) (F₂ := F₂) U L i) {p | p.proj ∈ U i})
    (hg : ∀ i, ContMDiffOn (IB.prod 𝓘(𝕜,F₂)) (IB.prod 𝓘(𝕜,F₁)) n
      (localInverse (F₁ := F₁) (F₂ := F₂) U L i) {p | p.proj ∈ U i}) : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂ where
  toEquiv := totalEquiv (F₁ := F₁) (F₂ := F₂) U hcover L
  continuous_toFun := (totalEquiv_contMDiff U hcover L hcompat IB hopen hf).continuous
  continuous_invFun := (totalEquiv_symm_contMDiff U hcover L hcompat IB hopen hg).continuous

end Analytic
end WP.Geometry.AnalyticBundleGluing
