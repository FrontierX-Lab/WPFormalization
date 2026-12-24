import Papers.WP.Proof.Geometry.ActualCoreLocalCotopForms
import Mathlib.Topology.PartitionOfUnity

noncomputable section
open scoped Topology Manifold ContDiff Bundle
open Set Metric Topology Filter Bundle

namespace WP.Geometry.HyperbolicCusps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M] {ι : Type*} [Fintype ι]

/-- A genuine section of the actual cotop bundle, formed from the actual local forms. -/
def nativeCotopBlend (e : ι → atlas (EuclideanHalfSpace 2) M)
    (ρ : PartitionOfUnity ι M) (p : M) : NativeCotopFiber p :=
  ∑ i, ρ i p • nativeCotopForm (e i) p

/-- A subordinate continuous partition makes the actual dependent-fiber blend continuous. -/
theorem nativeCotopBlend_continuous (e : ι → atlas (EuclideanHalfSpace 2) M)
    (ρ : PartitionOfUnity ι M) (hsub : ρ.IsSubordinate (fun i => (e i).val.source)) :
    Continuous (fun p => TotalSpace.mk' NativeCotopModel p (nativeCotopBlend e ρ p)) := by
  have heach (i : ι) :
      ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, NativeCotopModel)) 0
        (fun p => TotalSpace.mk' NativeCotopModel p (ρ i p • nativeCotopForm (e i) p)) := by
    have hr : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 0 (ρ i) := contMDiff_zero_iff.mpr (ρ i).continuous
    have hs : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, NativeCotopModel)) 0
        (fun p => TotalSpace.mk' NativeCotopModel p (nativeCotopForm (e i) p))
        (e i).val.source :=
      contMDiffOn_zero_iff.mpr (nativeCotopForm_continuousOn (e i))
    exact ContMDiffOn.smul_section_of_tsupport hr.contMDiffOn (e i).val.open_source (hsub i) hs
  have hsum : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, NativeCotopModel)) 0
      (fun p => TotalSpace.mk' NativeCotopModel p (nativeCotopBlend e ρ p)) := by
    exact ContMDiff.sum_section (s := Finset.univ) (fun i _ => heach i)
  exact contMDiff_zero_iff.mp hsum

/-- Positive genuine tangent changes prevent cancellation in the real cotop line. -/
theorem nativeCotopBlend_positive_coefficient (e : ι → atlas (EuclideanHalfSpace 2) M)
    (ρ : PartitionOfUnity ι M) (hsub : ρ.IsSubordinate (fun i => (e i).val.source))
    (hpos : ∀ (f g : atlas (EuclideanHalfSpace 2) M) (p : M),
      p ∈ f.val.source ∩ g.val.source →
        0 < ((tangentBundleCore (𝓡∂ 2) M).coordChange f g p).det)
    (f : atlas (EuclideanHalfSpace 2) M) (p : M) (hp : p ∈ f.val.source) :
    ∃ c : ℝ, 0 < c ∧ nativeCotopBlend e ρ p = c • nativeCotopForm f p := by
  classical
  let Z := tangentBundleCore (𝓡∂ 2) M
  have hmem (i : ι) (hi : ρ i p ≠ 0) : p ∈ (e i).val.source :=
    hsub i (subset_closure hi)
  let c := ∑ i, ρ i p * (Z.coordChange f (e i) p).det
  have hnonneg (i : ι) : 0 ≤ ρ i p * (Z.coordChange f (e i) p).det := by
    by_cases hi : ρ i p = 0
    · simp only [hi, zero_mul, le_refl]
    · exact mul_nonneg (ρ.nonneg i p) (hpos f (e i) p ⟨hp, hmem i hi⟩).le
  have hc : 0 < c := by
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ p)
    exact Finset.sum_pos' (fun j _ => hnonneg j)
      ⟨i, Finset.mem_univ _, mul_pos hi (hpos f (e i) p ⟨hp, hmem i hi.ne'⟩)⟩
  refine ⟨c, hc, ?_⟩
  calc
    nativeCotopBlend e ρ p =
        ∑ i, ρ i p • ((Z.coordChange f (e i) p).det • nativeCotopForm f p) := by
      apply Finset.sum_congr rfl
      intro i _hi
      by_cases hi : ρ i p = 0
      · simp only [hi, zero_smul]
      · rw [nativeCotopForm_change f (e i) p ⟨hp, hmem i hi⟩]
    _ = c • nativeCotopForm f p := by simp only [smul_smul, Finset.sum_smul, c]

theorem nativeCotopBlend_ne_zero (e : ι → atlas (EuclideanHalfSpace 2) M)
    (ρ : PartitionOfUnity ι M) (hsub : ρ.IsSubordinate (fun i => (e i).val.source))
    (hpos : ∀ (f g : atlas (EuclideanHalfSpace 2) M) (p : M),
      p ∈ f.val.source ∩ g.val.source →
        0 < ((tangentBundleCore (𝓡∂ 2) M).coordChange f g p).det) (p : M) :
    nativeCotopBlend e ρ p ≠ 0 := by
  let f : atlas (EuclideanHalfSpace 2) M := ⟨chartAt (EuclideanHalfSpace 2) p,
    chart_mem_atlas (EuclideanHalfSpace 2) p⟩
  have hp : p ∈ f.val.source := mem_chart_source (EuclideanHalfSpace 2) p
  obtain ⟨c, hc, heq⟩ := nativeCotopBlend_positive_coefficient e ρ hsub hpos f p hp
  rw [heq]
  exact smul_ne_zero hc.ne' (nativeCotopForm_ne_zero f p hp)

omit [Fintype ι] in
/-- This is an actual construction, using a subordinate partition of the given finite cover. -/
theorem exists_nativeContinuousPositiveCotop [Finite ι] [CompactSpace M] [T2Space M]
    (e : ι → atlas (EuclideanHalfSpace 2) M)
    (hcover : ∀ p : M, ∃ i, p ∈ (e i).val.source)
    (hpos : ∀ (f g : atlas (EuclideanHalfSpace 2) M) (p : M),
      p ∈ f.val.source ∩ g.val.source →
        0 < ((tangentBundleCore (𝓡∂ 2) M).coordChange f g p).det) :
    ∃ form : (p : M) → NativeCotopFiber p,
      Continuous (fun p => TotalSpace.mk' NativeCotopModel p (form p)) ∧
      (∀ p, form p ≠ 0) ∧
      ∀ (f : atlas (EuclideanHalfSpace 2) M) (p : M), p ∈ f.val.source →
        ∃ c : ℝ, 0 < c ∧ form p = c • nativeCotopForm f p := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    (s := (univ : Set M)) isClosed_univ (fun i => (e i).val.source)
    (fun i => (e i).val.open_source) (locallyFinite_of_finite _)
    (fun p _ => mem_iUnion.mpr (hcover p))
  exact ⟨nativeCotopBlend e ρ, nativeCotopBlend_continuous e ρ hρ,
    nativeCotopBlend_ne_zero e ρ hρ hpos,
    nativeCotopBlend_positive_coefficient e ρ hρ hpos⟩

end WP.Geometry.HyperbolicCusps
