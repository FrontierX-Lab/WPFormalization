import Papers.WP.Proof.Geometry.ActualFiniteCutSideParameters

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

/-- The actual original Gamma point fiber inside this SAME real fundamental domain. -/
def relativePointFiber (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o x : ℍ) : Set ℍ :=
  {y | y ∈ fundamentalDomain Γ C o ∧ OrbitSurface.projection Γ y = OrbitSurface.projection Γ x}

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C)
include hInv

/-- ALL actual fiber points come from precisely the genuine finite incident matrices,
not from an assumed side-gluing generator catalog. No compact quotient or whole-area input. -/
theorem relativePointFiber_eq_incident_image (x : fundamentalDomain Γ C o) :
    relativePointFiber Γ C o x =
      (fun γ : Γ => γ⁻¹ • x.val) '' (incidentTiles Γ o x.val : Set Γ) := by
  ext y
  constructor
  · intro hy
    let w : fundamentalDomain Γ C o := ⟨y, hy.1⟩
    have hp : fundamentalProjection Γ C o x = fundamentalProjection Γ C o w :=
      Subtype.ext hy.2.symm
    obtain ⟨γ, hγ, he⟩ := (fundamental_projection_fiber_contact Γ C o hInv x w).mp hp
    exact ⟨γ, (mem_incidentTiles_iff_distance_eq Γ o x x.property.1 γ).mpr hγ.2.2, he.symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hxC : x.val ∈ restrictedContact Γ C o γ :=
      ⟨x.property.2, x.property.1,
        (mem_incidentTiles_iff_distance_eq Γ o x x.property.1 γ).mp hγ⟩
    have hyC : γ⁻¹ • x.val ∈ restrictedContact Γ C o γ⁻¹ := by
      rw [← inv_smul_restrictedContact Γ C o hInv]
      exact ⟨x.val, hxC, rfl⟩
    exact ⟨⟨hyC.2.1, hyC.1⟩, OrbitSurface.projection_smul Γ γ⁻¹ x.val⟩

omit hInv [DiscreteTopology Γ] in
lemma inverse_incident_point_injective [IsCancelSMul Γ ℍ] (x : ℍ) :
    Function.Injective (fun γ : Γ => γ⁻¹ • x) := by
  intro γ δ he
  exact inv_injective (IsCancelSMul.right_cancel γ⁻¹ δ⁻¹ x he)

/-- Every actual original point fiber is finite, even for an unbounded relative domain. -/
theorem relativePointFiber_finite (x : fundamentalDomain Γ C o) :
    (relativePointFiber Γ C o x).Finite := by
  rw [relativePointFiber_eq_incident_image Γ C o hInv x]
  exact (incidentTiles Γ o x.val).finite_toSet.image _

theorem relativePointFiber_eq_singleton_of_no_nonunit_tie (x : fundamentalDomain Γ C o)
    (hnot : ∀ γ : Γ, γ ≠ 1 → dist x.val o ≠ dist x.val (γ • o)) :
    relativePointFiber Γ C o x = {x.val} := by
  rw [relativePointFiber_eq_incident_image Γ C o hInv x]
  ext y
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hunit : γ = 1 := by
      by_contra hn
      exact hnot γ hn ((mem_incidentTiles_iff_distance_eq Γ o x x.property.1 γ).mp hγ)
    simp only [hunit, inv_one, one_smul, mem_singleton_iff]
  · rintro rfl
    refine ⟨1, ?_, by simp⟩
    exact (mem_incidentTiles_iff_distance_eq Γ o x x.property.1 1).mpr (by simp)

theorem relativePointFiber_eq_pair_of_unique_nonunit_tie (x : fundamentalDomain Γ C o)
    (γ : Γ) (_hγ : γ ≠ 1) (htie : dist x.val o = dist x.val (γ • o))
    (hunique : ∀ δ : Γ, δ ≠ 1 → dist x.val o = dist x.val (δ • o) → δ = γ) :
    relativePointFiber Γ C o x = {x.val, γ⁻¹ • x.val} := by
  rw [relativePointFiber_eq_incident_image Γ C o hInv x]
  ext y
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    by_cases hunit : δ = 1
    · simp only [hunit, inv_one, one_smul, mem_insert_iff, mem_singleton_iff, true_or]
    · have he := hunique δ hunit
        ((mem_incidentTiles_iff_distance_eq Γ o x x.property.1 δ).mp hδ)
      simp only [he, mem_insert_iff, mem_singleton_iff, or_true]
  · intro hy
    rcases hy with he | he
    · exact ⟨1, (mem_incidentTiles_iff_distance_eq Γ o x x.property.1 1).mpr (by simp),
        by simpa only [inv_one, one_smul] using he.symm⟩
    · exact ⟨γ, (mem_incidentTiles_iff_distance_eq Γ o x x.property.1 γ).mpr htie, he.symm⟩

/-- Original relative INTERIOR points have no nontrivial orbit identification. -/
theorem relativePointFiber_eq_singleton_of_interior [IsCancelSMul Γ ℍ] (x : fundamentalDomain Γ C o)
    (hx : x.val ∈ interior (fundamentalDomain Γ C o)) :
    relativePointFiber Γ C o x = {x.val} := by
  apply relativePointFiber_eq_singleton_of_no_nonunit_tie Γ C o hInv x
  intro γ hγ htie
  have hxDir : x.val ∈ interior (dirichletCell Γ o) := interior_mono inter_subset_left hx
  have hxFr : x.val ∈ frontier (dirichletCell Γ o) := by
    rw [frontier_dirichletCell_eq]
    exact ⟨x.property.1, mem_iUnion.mpr ⟨⟨γ, hγ⟩, htie⟩⟩
  exact hxFr.2 hxDir

end WP.Geometry.HyperbolicModel.ConvexDomain
