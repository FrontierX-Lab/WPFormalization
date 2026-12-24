import Papers.WP.Proof.Geometry.FiniteDirichletRegion
import Papers.WP.Proof.Geometry.FiniteCuspLowCover

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Construct the finite candidate and an actual ambient open neighbourhood
of D on which exactly the original full comparisons hold. The candidate is
not presumed to be contained in this open neighbourhood. -/
theorem exists_finite_candidate_open_neighbourhood (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    ∃ F : Finset Γ, ∃ U : Set ℍ, IsOpen U ∧ dirichletCell Γ o ⊆ U ∧
      finiteDirichletRegion Γ o F ∩ U = dirichletCell Γ o := by
  classical
  obtain ⟨P, q, Y, Fhigh, hdata, K, _, R, _, hKR, _, _, hcover⟩ :=
    exists_compact_low_cusp_cover Γ hf o ho
  let S := finiteMeetingPrimitiveLifts Γ hf o ho
  let F₀ := localMovers Γ o (R + 1)
  let Ftail := Finset.univ.biUnion Fhigh
  let F := F₀ ∪ Ftail
  let U := ball o (R + 1) ∪ ⋃ i : S, {z : ℍ | Y i < ((P i)⁻¹ • z).im}
  have hF₀ : F₀ ⊆ F := Finset.subset_union_left
  have hFi (i : S) : Fhigh i ⊆ F := by
    intro a ha
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)
  have hU : IsOpen U := isOpen_ball.union (isOpen_iUnion (fun i =>
    isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp
      (isometry_smul ℍ (P i)⁻¹).continuous)))
  have hDU : dirichletCell Γ o ⊆ U := by
    intro z hz
    rcases hcover hz with hK | hH
    · left
      have hR : dist z o ≤ R := hKR hK
      change dist z o < R + 1
      linarith
    · exact Or.inr hH
  refine ⟨F, U, hU, hDU, ?_⟩
  apply subset_antisymm
  · rintro z ⟨hzF, hzU⟩
    rcases hzU with hzB | hzH
    · apply (mem_dirichletCell_iff_local Γ o z (R + 1) (ball_subset_closedBall hzB)).mpr
      intro a ha
      have haF : a ∈ F₀ := by
        simpa only [F₀, mem_localMovers, boundedMovers, mem_ofPred_eq] using ha
      exact hzF a (hF₀ haF)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hzH
      exact ((hdata i).2.2.2 z hi).mpr (fun a ha => hzF a (hFi i ha))
  · exact fun z hz => ⟨dirichletCell_subset_finiteRegion Γ o F hz, hDU hz⟩

end WP.Geometry.HyperbolicDirichlet
