import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! A common smooth ambient scalar extension near the complete original level. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators

namespace WP.Spectral.RelativeGeodesic

variable {M H E ι : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace H] [ChartedSpace H M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

/-- Local smooth lifts of the same physical scalar glue to a smooth
ambient function agreeing with it on a neighbourhood of the complete compact level. -/
theorem exists_smooth_ambient_extension_of_local_scalar_lifts
    (K : Set M) (hK : IsCompact K) (C : Set M) (u : C → ℝ)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hCover : K ⊆ ⋃ i, U i)
    (f : ι → M → ℝ) (hf : ∀ i, CMDiff[U i] ∞ (f i))
    (hAgree : ∀ i (x : C), x.val ∈ U i → f i x.val = u x) :
    ∃ (F : M → ℝ) (W : Set M), CMDiff ∞ F ∧ IsOpen W ∧ K ⊆ W ∧
      ∀ x : C, x.val ∈ W → F x.val = u x := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K₀,hK₀,hKint,hK₀U⟩ := exists_compact_between hK (isOpen_iUnion hU) hCover
  obtain ⟨T,hT⟩ := hK₀.elim_finite_subcover U hU hK₀U
  have hSubCover : K₀ ⊆ ⋃ i : ↥T, U i.val := by
    intro x hx
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hT hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK₀.isClosed
    (fun i : ↥T => U i.val) (fun i => hU i.val) hSubCover
  let G (i : ↥T) (x : M) := ρ i x * f i.val x
  have hG (i : ↥T) : CMDiff ∞ (G i) := by
    have hInside : CMDiff[U i.val] ∞ (G i) := (ρ i).contMDiff.contMDiffOn.mul (hf i.val)
    have hOut : CMDiff[(tsupport (ρ i : M → ℝ))ᶜ] ∞ (G i) := by
      apply (contMDiffOn_const (c := (0 : ℝ))).congr
      intro x hx
      have h0 : ρ i x = 0 := notMem_support.mp (fun h => hx (subset_tsupport _ h))
      simp [G,h0]
    exact contMDiff_of_contMDiffOn_union_of_isOpen hInside hOut
      (Set.compl_subset_iff_union.mp (Set.compl_subset_compl.mpr (hρ i)))
      (hU i.val) (isOpen_compl_iff.mpr (isClosed_tsupport _))
  let F (x : M) := ∑ i : ↥T, G i x
  have hF : CMDiff ∞ F := contMDiff_finsetSum (t := Finset.univ) (fun i _ => hG i)
  refine ⟨F,interior K₀,hF,isOpen_interior,hKint,?_⟩
  intro x hx
  have hTerm (i : ↥T) : G i x.val = ρ i x.val * u x := by
    by_cases h0 : ρ i x.val = 0
    · simp [G,h0]
    · have hUi : x.val ∈ U i.val := hρ i (subset_tsupport _ (mem_support.mpr h0))
      exact congrArg (fun a => ρ i x.val * a) (hAgree i.val x hUi)
  have hSum : ∑ i : ↥T, ρ i x.val = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (interior_subset hx)
  change ∑ i : ↥T, G i x.val = u x
  simp_rw [hTerm]
  rw [← Finset.sum_mul,hSum,one_mul]

end WP.Spectral.RelativeGeodesic
