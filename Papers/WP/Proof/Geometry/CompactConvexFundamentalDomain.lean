import Papers.WP.Proof.Geometry.CompactConvexBoundaryCatalog
import Papers.WP.Proof.Geometry.ActualDirichletOpenCells
import Papers.WP.Proof.Geometry.RelativeClopenExhaustion

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)

/-- The actual full Dirichlet cell, cut by the same invariant geometric domain. -/
def fundamentalDomain : Set ℍ := dirichletCell Γ o ∩ C

lemma fundamentalDomain_eq_lift (hInv : Invariant Γ C) :
    fundamentalDomain Γ C o = dirichletLift Γ o (imageDomain Γ C) := by
  rw [dirichletLift, preimage_imageDomain Γ C hInv]
  rfl

lemma fundamentalDomain_closed (hc : IsClosed C) : IsClosed (fundamentalDomain Γ C o) :=
  (isClosed_dirichletCell Γ o).inter hc

lemma fundamentalDomain_klein_convex (hconv : GeodesicallyConvex C) :
    Convex ℝ (klein '' fundamentalDomain Γ C o) := by
  have he : klein '' fundamentalDomain Γ C o =
      klein '' dirichletCell Γ o ∩ klein '' C := by
    exact Set.image_inter klein_injective
  rw [he]
  exact (convex_klein_dirichletCell Γ o).inter (convex_klein_image C hconv)

/-- The map is the original orbit projection, with its actual Q codomain. -/
def fundamentalProjection (z : fundamentalDomain Γ C o) : Space Γ C :=
  ⟨OrbitSurface.projection Γ z, ⟨z, z.property.2, rfl⟩⟩

@[simp] lemma fundamentalProjection_val (z : fundamentalDomain Γ C o) :
    (fundamentalProjection Γ C o z).val = OrbitSurface.projection Γ z := rfl

lemma continuous_fundamentalProjection : Continuous (fundamentalProjection Γ C o) :=
  ((OrbitSurface.continuous_projection Γ).comp continuous_subtype_val).subtype_mk _

/-- Equality with the already proved general restricted projection, on the same points. -/
lemma fundamentalProjection_eq_actual (hInv : Invariant Γ C) :
    fundamentalProjection Γ C o = actualDirichletLiftProjection Γ o (imageDomain Γ C) ∘
      Homeomorph.setCongr (fundamentalDomain_eq_lift Γ C o hInv) := rfl

variable [DiscreteTopology Γ]

lemma fundamentalDomain_compact (hInv : Invariant Γ C) (hQ : IsCompact (imageDomain Γ C)) :
    IsCompact (fundamentalDomain Γ C o) := by
  rw [fundamentalDomain_eq_lift Γ C o hInv]
  exact isCompact_dirichletLift Γ o _ hQ

lemma fundamentalProjection_closed (hInv : Invariant Γ C) :
    IsClosedMap (fundamentalProjection Γ C o) := by
  rw [fundamentalProjection_eq_actual Γ C o hInv]
  exact (isClosedMap_actualDirichletLiftProjection Γ o _).comp
    (Homeomorph.setCongr (fundamentalDomain_eq_lift Γ C o hInv)).isClosedMap

lemma fundamentalProjection_surjective (hInv : Invariant Γ C) :
    Function.Surjective (fundamentalProjection Γ C o) := by
  rw [fundamentalProjection_eq_actual Γ C o hInv]
  exact (surjective_actualDirichletLiftProjection Γ o _).comp
    (Homeomorph.setCongr (fundamentalDomain_eq_lift Γ C o hInv)).surjective

lemma fundamentalProjection_quotient (hInv : Invariant Γ C) :
    IsQuotientMap (fundamentalProjection Γ C o) :=
  (fundamentalProjection_closed Γ C o hInv).isQuotientMap
    (continuous_fundamentalProjection Γ C o) (fundamentalProjection_surjective Γ C o hInv)

variable [IsCancelSMul Γ ℍ]

lemma center_interior_fundamentalDomain (ho : o ∈ interior C) :
    o ∈ interior (fundamentalDomain Γ C o) := by
  rw [fundamentalDomain, interior_inter]
  exact ⟨explicit_ball_subset_interior Γ o (mem_ball_self (dirichletRadius_pos Γ o)), ho⟩

/-- Finite comparisons are proved globally only inside C, never for the whole ambient cell. -/
theorem exists_fundamentalDomain_finite_cut (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hQ : IsCompact (imageDomain Γ C)) :
    ∃ G : Finset Γ, 1 ∉ G ∧
      fundamentalDomain Γ C o = C ∩ finiteDirichletRegion Γ o G := by
  classical
  have hK := fundamentalDomain_compact Γ C o hInv hQ
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 o
  let G := (localMovers Γ o (R + 1)).erase 1
  have hlocal : (C ∩ finiteDirichletRegion Γ o G) ∩ ball o (R + 1) =
      fundamentalDomain Γ C o := by
    apply subset_antisymm
    · rintro z ⟨⟨hzC, hzG⟩, hzB⟩
      refine ⟨(mem_dirichletCell_iff_local Γ o z (R + 1) (ball_subset_closedBall hzB)).mpr ?_, hzC⟩
      intro γ hγ
      by_cases h1 : γ = 1
      · simp [h1]
      · apply hzG γ
        apply Finset.mem_erase.mpr
        refine ⟨h1, ?_⟩
        simpa only [mem_localMovers, boundedMovers, mem_ofPred_eq] using hγ
    · intro z hz
      refine ⟨⟨hz.2, fun γ _ => hz.1 γ⟩, ?_⟩
      have hh := hKR hz
      change dist z o < R + 1
      have : dist z o ≤ R := hh
      linarith
  have hCand : IsPreconnected (C ∩ finiteDirichletRegion Γ o G) := by
    have hEq : klein '' (C ∩ finiteDirichletRegion Γ o G) =
        klein '' C ∩ klein '' finiteDirichletRegion Γ o G :=
      Set.image_inter klein_injective
    have hk := (convex_klein_image C hconv).inter (convex_klein_finiteRegion Γ o G)
    rw [← hEq] at hk
    have hemb : IsEmbedding klein := by
      change IsEmbedding ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
      exact IsEmbedding.subtypeVal.comp kleinHomeomorph.isEmbedding
    exact hemb.isInducing.isPreconnected_image.mp hk.isPreconnected
  refine ⟨G, Finset.notMem_erase 1 _, ?_⟩
  apply eq_candidate_of_open_local_equality _ _ (ball o (R + 1))
    (fundamentalDomain_closed Γ C o hc) hCand isOpen_ball
  · exact fun z hz => ⟨hz.2, fun γ _ => hz.1 γ⟩
  · intro z hz
    have hh : dist z o ≤ R := hKR hz
    change dist z o < R + 1
    linarith
  · exact hlocal
  · exact ⟨o, interior_subset (center_interior_fundamentalDomain Γ C o ho)⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
