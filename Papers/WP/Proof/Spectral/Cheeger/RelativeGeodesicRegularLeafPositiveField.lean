import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafLocalFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Finite compactly supported assembly of coherently oriented local fields. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators

namespace WP.Spectral.RelativeGeodesic

variable {M H E ι : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace H] [ChartedSpace H M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

/-- Finitely many compactly supported weights patch smooth local
sections and preserve their common annihilating and positive covectors. -/
theorem exists_compact_supported_oriented_manifold_field
    (K : Set M) (hK : IsCompact K) (U : ι → Set M)
    (hU : ∀ i, IsOpen (U i)) (hUC : ∀ i, IsCompact (closure (U i))) (hCover : K ⊆ ⋃ i, U i)
    (v : ι → (x : M) → TangentSpace I x)
    (hV : ∀ i, CMDiff[U i] ∞ (fun x => (⟨x,v i x⟩ : TangentBundle I M)))
    (ℓ ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (hTang : ∀ i x, x ∈ U i → ℓ x (v i x) = 0)
    (hPos : ∀ i x, x ∈ K → x ∈ U i → 0 < ψ x (v i x)) :
    ∃ (V : (x : M) → TangentSpace I x) (S : Set M),
      CMDiff ∞ (fun x => (⟨x,V x⟩ : TangentBundle I M)) ∧ IsCompact S ∧
      (∀ x ∉ S, V x = 0) ∧ (∀ x, ℓ x (V x) = 0) ∧ ∀ x ∈ K, 0 < ψ x (V x) := by
  classical
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U hU hCover
  have hSubCover : K ⊆ ⋃ i : ↥T, U i.val := by
    intro x hx
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hT hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK.isClosed
    (fun i : ↥T => U i.val) (fun i => hU i.val) hSubCover
  let V (x : M) := ∑ i : ↥T, ρ i x • v i.val x
  let S := ⋃ i : ↥T, closure (U i.val)
  have hSV : IsCompact S := isCompact_iUnion (fun i : ↥T => hUC i.val)
  have hUi (x : M) (i : ↥T) (h : ρ i x ≠ 0) : x ∈ U i.val :=
    hρ i (subset_tsupport _ (mem_support.mpr h))
  have hVIt (i : ↥T) : CMDiff ∞ (fun x => (⟨x,ρ i x • v i.val x⟩ : TangentBundle I M)) :=
    ContMDiffOn.smul_section_of_tsupport (ρ i).contMDiff.contMDiffOn (hU i.val) (hρ i) (hV i.val)
  have hVS : CMDiff ∞ (fun x => (⟨x,V x⟩ : TangentBundle I M)) := by
    exact ContMDiff.sum_section (s := Finset.univ) (fun i _ => hVIt i)
  refine ⟨V,S,hVS,hSV,?_,?_,?_⟩
  · intro x hx
    apply Finset.sum_eq_zero
    intro i _
    have h0 : ρ i x = 0 := by
      by_contra he
      exact hx (mem_iUnion.mpr ⟨i,subset_closure (hUi x i he)⟩)
    rw [h0,zero_smul]
  · intro x
    change ℓ x (∑ i : ↥T, ρ i x • v i.val x) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h0 : ρ i x = 0
    · simp [h0]
    · rw [map_smul,hTang i.val x (hUi x i h0),smul_zero]
  · intro x hx
    change 0 < ψ x (∑ i : ↥T, ρ i x • v i.val x)
    rw [map_sum]
    have hTerm (i : ↥T) : 0 ≤ ψ x (ρ i x • v i.val x) := by
      by_cases h0 : ρ i x = 0
      · simp [h0]
      · rw [map_smul,smul_eq_mul]
        exact mul_nonneg (ρ.nonneg i x) (hPos i.val x hx (hUi x i h0)).le
    obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem hx
    apply Finset.sum_pos' (fun j _ => hTerm j)
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [map_smul,smul_eq_mul]
    exact mul_pos hi (hPos i.val x hx (hUi x i hi.ne'))

variable [CompleteSpace E] [BoundarylessManifold I M]

/-- The locally compatible oriented field generates a complete real
action while retaining both pointwise differential properties. -/
theorem exists_complete_flow_of_oriented_manifold_fields
    (K : Set M) (hK : IsCompact K) (U : ι → Set M)
    (hU : ∀ i, IsOpen (U i)) (hUC : ∀ i, IsCompact (closure (U i))) (hCover : K ⊆ ⋃ i, U i)
    (v : ι → (x : M) → TangentSpace I x)
    (hV : ∀ i, CMDiff[U i] ∞ (fun x => (⟨x,v i x⟩ : TangentBundle I M)))
    (ℓ ψ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (hTang : ∀ i x, x ∈ U i → ℓ x (v i x) = 0)
    (hPos : ∀ i x, x ∈ K → x ∈ U i → 0 < ψ x (v i x)) :
    ∃ (V : (x : M) → TangentSpace I x) (A : AddAction ℝ M),
      CMDiff ∞ (fun x => (⟨x,V x⟩ : TangentBundle I M)) ∧
      (∀ x, ℓ x (V x) = 0) ∧ (∀ x ∈ K, 0 < ψ x (V x)) ∧
      ∀ x : M, IsMIntegralCurve (fun t : ℝ => A.vadd t x) V := by
  obtain ⟨V,S,hVS,hSC,hV0,hVT,hVP⟩ :=
    exists_compact_supported_oriented_manifold_field I K hK U hU hUC hCover v hV ℓ ψ hTang hPos
  obtain ⟨A,hA⟩ := exists_addAction_of_compact_supported_manifold_field V
    (hVS.of_le (by simp)) S hSC hV0
  exact ⟨V,A,hVS,hVT,hVP,hA⟩

end WP.Spectral.RelativeGeodesic
