import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Finite smooth chart weights for compactly supported flux, with their
pointwise exterior-derivative terms cancelling on the support. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff Manifold Topology

namespace WP.Spectral.RelativeGeodesic

/-- Select finitely many relatively compact charts with smooth weights
that sum to one in a neighborhood of the full motion support. -/
theorem exists_finite_compact_smooth_flux_chart_weights
    {M H F ι : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace H] [ChartedSpace H M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (I : ModelWithCorners ℝ F H) [IsManifold I (⊤ : ℕ∞) M]
    (K V : Set M) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hUC : ∀ i, IsCompact (closure (U i))) (hCover : V ⊆ ⋃ i, U i) :
    ∃ (T : Finset ι) (w : (↥T) → M → ℝ),
      (∀ i, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (w i) ∧ HasCompactSupport (w i) ∧
        tsupport (w i) ⊆ U i.val) ∧
      ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, ∑ i, w i x = 1 := by
  classical
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨H₀,hH,hKH,hHV⟩ := exists_compact_between hK hV hKV
  obtain ⟨T,hT⟩ := hH.elim_finite_subcover U hU (hHV.trans hCover)
  have hUT : H₀ ⊆ ⋃ i : ↥T, U i.val := by
    intro x hx
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hT hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hix⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hH.isClosed
    (fun i : ↥T => U i.val) (fun i => hU i.val) hUT
  refine ⟨T,fun i => ρ i,?_,interior H₀,isOpen_interior,hKH,?_⟩
  · intro i
    exact ⟨(ρ i).contMDiff,(hUC i.val).of_isClosed_subset (isClosed_tsupport _) ((hρ i).trans subset_closure),hρ i⟩
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (interior_subset hx)

/-- The residual terms from differentiating a finite partition disappear
at every point where the weights sum locally to one. Where the physical
flux vanishes the same cancellation holds without a partition condition. -/
theorem flux_partition_weight_derivatives_cancel
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (w : ι → E → ℝ) (a b : E) (A B : E → ℝ) (K : Set E)
    (hDiff : ∀ i x, DifferentiableAt ℝ (w i) x)
    (hUnity : ∀ x ∈ K, (fun z => ∑ i : ι, w i z) =ᶠ[𝓝 x] fun _ => 1)
    (hOutside : ∀ x ∉ K, A x = 0 ∧ B x = 0)
    (x : E) :
    ∑ i : ι, (fderiv ℝ (w i) x a * B x - fderiv ℝ (w i) x b * A x) = 0 := by
  classical
  by_cases hK : x ∈ K
  · have hD : (∑ i : ι, fderiv ℝ (w i) x) = 0 := by
      rw [← fderiv_fun_sum (fun i _ => hDiff i x), (hUnity x hK).fderiv_eq]
      exact fderiv_const_apply (1 : ℝ)
    have hSum (v : E) : ∑ i : ι, fderiv ℝ (w i) x v = 0 := by
      have hx := congrArg (fun l : E →L[ℝ] ℝ => l v) hD
      simpa only [sum_apply,zero_apply] using hx
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,hSum,hSum,zero_mul,zero_mul,sub_self]
  · obtain ⟨ha,hb⟩ := hOutside x hK
    simp only [ha,hb,mul_zero,sub_self,Finset.sum_const_zero]

end WP.Spectral.RelativeGeodesic
