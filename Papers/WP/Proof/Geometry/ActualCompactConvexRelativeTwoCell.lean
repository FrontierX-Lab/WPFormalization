import Papers.WP.Proof.Geometry.CompactConvexFundamentalBoundary
import Papers.WP.Proof.Geometry.CompactConvexFundamentalDisk
import Papers.WP.Proof.Geometry.CompactRelativeTwoCell

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Topology.RelativeTwoCell

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

omit [DiscreteTopology Γ] in
lemma fundamental_interior_frontier_disjoint (hc : IsClosed C) :
    Disjoint (OrbitSurface.projection Γ '' interior (fundamentalDomain Γ C o))
      (OrbitSurface.projection Γ '' frontier (fundamentalDomain Γ C o)) := by
  rw [(fundamentalDomain_closed Γ C o hc).frontier_eq]
  exact projection_interior_boundary_disjoint Γ o _ inter_subset_left

/-- A true characteristic map on the original actual quotient, at the fixed same center. -/
theorem exists_fundamental_characteristic (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hQ : IsCompact (imageDomain Γ C)) :
    ∃ χ : (Fin 2 → ℝ) → Space Γ C,
      ContinuousOn χ (closedBall 0 1) ∧
      BijOn χ (ball 0 1) (fundamentalSkeleton Γ C o)ᶜ ∧
      MapsTo χ (sphere 0 1) (fundamentalSkeleton Γ C o) ∧
      χ '' closedBall 0 1 = univ := by
  classical
  obtain ⟨e, hI, hF⟩ := exists_fundamental_disk_homeomorph Γ C o hInv hconv ho hQ
  let q := fundamentalProjection Γ C o
  let χ : (Fin 2 → ℝ) → Space Γ C := fun x =>
    if hx : x ∈ closedBall 0 1 then q (e ⟨x, hx⟩)
    else q ⟨o, interior_subset (center_interior_fundamentalDomain Γ C o ho)⟩
  have hχ (x : Fin 2 → ℝ) (hx : x ∈ closedBall 0 1) : χ x = q (e ⟨x, hx⟩) :=
    dite_eq_left hx
  have hqc : Continuous q := continuous_fundamentalProjection Γ C o
  have hd := fundamental_interior_frontier_disjoint Γ C o hc
  refine ⟨χ, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hqc.comp e.continuous).congr (fun x => (hχ x x.property).symm)
  · intro x hx
    rw [hχ x (ball_subset_closedBall hx)]
    intro hb
    obtain ⟨w, hw, he⟩ := hb
    apply hd.le_bot
    refine ⟨⟨e ⟨x, ball_subset_closedBall hx⟩,
      (hI _).mpr hx, rfl⟩, w, hw, ?_⟩
    exact congrArg Subtype.val he
  · intro x hx y hy he
    rw [hχ x (ball_subset_closedBall hx), hχ y (ball_subset_closedBall hy)] at he
    have hxy : e ⟨x, ball_subset_closedBall hx⟩ = e ⟨y, ball_subset_closedBall hy⟩ := by
      apply Subtype.ext
      apply interior_dirichlet_projection_fiber Γ o _ _
        (interior_mono inter_subset_left ((hI _).mpr hx))
        (e ⟨y, ball_subset_closedBall hy⟩).property.1
      exact congrArg Subtype.val he
    exact congrArg Subtype.val (e.injective hxy)
  · intro y hy
    obtain ⟨z, hz⟩ := fundamentalProjection_surjective Γ C o hInv y
    have hzI : z.val ∈ interior (fundamentalDomain Γ C o) := by
      by_contra hn
      apply hy
      refine ⟨z, ?_, hz⟩
      rw [(fundamentalDomain_closed Γ C o hc).frontier_eq]
      exact ⟨z.property, hn⟩
    let x := e.symm z
    have hxI : x.val ∈ ball 0 1 := (hI x).mp (by simpa only [x, e.apply_symm_apply] using hzI)
    refine ⟨x.val, hxI, ?_⟩
    rw [hχ x.val x.property]
    exact (congrArg q (e.apply_symm_apply z)).trans hz
  · intro x hx
    rw [hχ x (sphere_subset_closedBall hx)]
    exact ⟨e ⟨x, sphere_subset_closedBall hx⟩, (hF _).mpr hx, rfl⟩
  · apply eq_univ_of_forall
    intro y
    obtain ⟨z, hz⟩ := fundamentalProjection_surjective Γ C o hInv y
    let x := e.symm z
    refine ⟨x.val, x.property, ?_⟩
    rw [hχ x.val x.property]
    exact (congrArg q (e.apply_symm_apply z)).trans hz

/-- The same Q has one genuine relative 2-cell over its projected full frontier.
The attaching base includes seams; it has not been given an absolute CW structure. -/
theorem exists_compact_convex_relative_two_cell_at_center
    (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hQ : IsCompact (imageDomain Γ C)) :
    ∃ χ : (Fin 2 → ℝ) → Space Γ C,
      ContinuousOn χ (closedBall 0 1) ∧
      BijOn χ (ball 0 1) (fundamentalSkeleton Γ C o)ᶜ ∧
      MapsTo χ (sphere 0 1) (fundamentalSkeleton Γ C o) ∧
      χ '' closedBall 0 1 = univ ∧
      ∃ c : RelCWComplex (univ : Set (Space Γ C)) (fundamentalSkeleton Γ C o),
        @RelCWComplex.Finite (Space Γ C) _ univ (fundamentalSkeleton Γ C o) c ∧
        Nat.card (c.cell 2) = 1 ∧ (∀ n : ℕ, n ≠ 2 → IsEmpty (c.cell n)) := by
  obtain ⟨χ, hχ, hb, hs, hcover⟩ := exists_fundamental_characteristic Γ C o hInv hc hconv ho hQ
  have hB := fundamentalSkeleton_closed Γ C o hInv
  have hcover' : fundamentalSkeleton Γ C o ∪ χ '' closedBall 0 1 = univ := by
    rw [hcover, union_univ]
  let c := compactDiskRelativeCW (fundamentalSkeleton Γ C o) χ hχ hb hs hB hcover'
  refine ⟨χ, hχ, hb, hs, hcover, c,
    compactDiskRelativeCW_finite _ _ _ _ _ _ _, ?_, ?_⟩
  · change Nat.card (ULift (PLift ((2 : ℕ) = 2))) = 1
    simp
  · intro n hn
    change IsEmpty (ULift (PLift (n = 2)))
    exact ⟨fun i => hn i.down.down⟩

/-- All data use one center and one actual fundamental domain; the normal hypotheses
construct every finite cut, support list and characteristic map rather than assuming them. -/
theorem exists_actual_compact_convex_relative_two_cell
    (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hI : (interior C).Nonempty) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) :
    ∃ o : ℍ, o ∈ interior C ∧ IsCompact (fundamentalDomain Γ C o) ∧
      ∃ (G : Finset Γ) (P : Finset SL(2, ℝ)), 1 ∉ G ∧
        fundamentalDomain Γ C o = C ∩ finiteDirichletRegion Γ o G ∧
        (∀ p ∈ P, Set.range (Axial.conjugateAxis p) ⊆ frontier C) ∧
        frontier (fundamentalDomain Γ C o) ⊆
          (⋃ g ∈ G, {z ∈ fundamentalDomain Γ C o | dist z o = dist z (g • o)}) ∪
          (⋃ p ∈ P, fundamentalDomain Γ C o ∩ Set.range (Axial.conjugateAxis p)) ∧
        fundamentalProjection Γ C o '' {z : fundamentalDomain Γ C o | z.val ∈ frontier C} =
          boundary Γ C ∧
        IsClosed (fundamentalSkeleton Γ C o) ∧ boundary Γ C ⊆ fundamentalSkeleton Γ C o ∧
        ∃ χ : (Fin 2 → ℝ) → Space Γ C,
          ContinuousOn χ (closedBall 0 1) ∧
          BijOn χ (ball 0 1) (fundamentalSkeleton Γ C o)ᶜ ∧
          MapsTo χ (sphere 0 1) (fundamentalSkeleton Γ C o) ∧
          χ '' closedBall 0 1 = univ ∧
          ∃ c : RelCWComplex (univ : Set (Space Γ C)) (fundamentalSkeleton Γ C o),
            @RelCWComplex.Finite (Space Γ C) _ univ (fundamentalSkeleton Γ C o) c ∧
            Nat.card (c.cell 2) = 1 ∧ (∀ n : ℕ, n ≠ 2 → IsEmpty (c.cell n)) := by
  obtain ⟨o, ho⟩ := hI
  obtain ⟨G, P, hG, hcut, hP, hsupp⟩ :=
    exists_fundamental_finite_frontier_support Γ C o hInv hc hconv ho hgeo hQ
  exact ⟨o, ho, fundamentalDomain_compact Γ C o hInv hQ, G, P, hG, hcut, hP, hsupp,
    physical_boundary_image Γ C o hInv,
    fundamentalSkeleton_closed Γ C o hInv, physical_boundary_subset_skeleton Γ C o hInv hc,
    exists_compact_convex_relative_two_cell_at_center Γ C o hInv hc hconv ho hQ⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
