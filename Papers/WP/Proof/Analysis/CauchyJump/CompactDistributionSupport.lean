module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section
open Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace WP.V5.Task2.CriticalMoving.CauchyJump

abbrev SupportTest := TestFunction (⊤ : Opens ℝ) ℝ ⊤
abbrev SupportDistribution := Distribution (⊤ : Opens ℝ) ℂ ⊤

/-- The distribution vanishes on the complement of its actual distributional
support. A finite subordinate smooth partition splits the original test. -/
theorem vanishes_off_distribution_support (T : SupportDistribution) :
    Distribution.IsVanishingOn (fun φ : SupportTest ↦ T φ)
      (Distribution.dsupport (fun φ : SupportTest ↦ T φ))ᶜ := by
  classical
  intro φ hφ
  let S := Distribution.dsupport (fun φ : SupportTest ↦ T φ)
  have hLocal (x : ↥(Sᶜ)) : ∃ U : Set ℝ,
      Distribution.IsVanishingOn (fun φ : SupportTest ↦ T φ) U ∧ IsOpen U ∧ x.val ∈ U :=
    (Distribution.notMem_dsupport_iff x.val).mp x.property
  choose U hVanish hOpen hMem using hLocal
  have hCover : tsupport φ ⊆ ⋃ x, U x := by
    intro x hx
    exact mem_iUnion_of_mem ⟨x, hφ hx⟩ (hMem ⟨x, hφ hx⟩)
  obtain ⟨I, hI⟩ := φ.hasCompactSupport.elim_finite_subcover U hOpen hCover
  let W : ↥I → Set ℝ := fun i ↦ U i.val
  have hW : tsupport φ ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
    exact mem_iUnion_of_mem ⟨i, hi⟩ hxi
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ)) (isClosed_tsupport φ) W (fun i ↦ hOpen i.val) hW
  let piece (i : ↥I) : SupportTest :=
    ⟨fun x ↦ ρ i x * φ x, (ρ i).contMDiff.contDiff.mul φ.contDiff,
      φ.hasCompactSupport.mul_left, subset_univ _⟩
  have hPiece (i : ↥I) : T (piece i) = 0 :=
    hVanish i.val (piece i) ((tsupport_mul_subset_left (f := fun x ↦ ρ i x) (g := φ)).trans (hρ i))
  have hSum : φ = ∑ i, piece i := by
    ext x
    let ev : SupportTest →+ ℝ :=
      { toFun := fun f ↦ f x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change ev φ = ev (∑ i, piece i)
    rw [map_sum]
    change φ x = ∑ i, ρ i x * φ x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [ρ.sum_finsupport' x hx (Finset.subset_univ _), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  change T φ = 0
  rw [hSum, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hPiece i

/-- Agreement on a neighborhood of the original support suffices for equality
of pairings with the distribution. -/
theorem distribution_eq_of_agrees_near_support (T : SupportDistribution)
    {φ ψ : SupportTest} {U : Set ℝ} (hU : IsOpen U)
    (hS : Distribution.dsupport (fun φ : SupportTest ↦ T φ) ⊆ U)
    (hEq : EqOn (φ : ℝ → ℝ) ψ U) :
    T φ = T ψ := by
  have ht : tsupport (φ - ψ) ⊆ (Distribution.dsupport (fun φ : SupportTest ↦ T φ))ᶜ := by
    apply (closure_minimal ?_ hU.isClosed_compl).trans (compl_subset_compl.mpr hS)
    intro x hx
    simp only [mem_compl_iff]
    intro hxu
    apply hx
    change φ x - ψ x = 0
    exact sub_eq_zero.mpr (hEq hxu)
  have h := vanishes_off_distribution_support T (φ - ψ) ht
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

end WP.V5.Task2.CriticalMoving.CauchyJump
