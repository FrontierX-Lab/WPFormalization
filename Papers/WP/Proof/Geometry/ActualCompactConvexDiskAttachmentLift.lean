import Papers.WP.Proof.Geometry.ActualCompactConvexAbsoluteCW
import Papers.WP.Proof.Topology.SingleDiskSecondHomologyKernel

set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Topology.SingleTwoCell
open WP.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

/-- The old characteristic-map recipe, with its chosen disk homeomorphism retained. -/
def characteristicFromDisk
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o) :
    (Fin 2 → ℝ) → Space Γ C := fun x =>
  if hx : x ∈ closedBall 0 1 then fundamentalProjection Γ C o (e ⟨x, hx⟩)
    else if hO : o ∈ fundamentalDomain Γ C o then fundamentalProjection Γ C o ⟨o, hO⟩
      else fundamentalProjection Γ C o (e ⟨0, by simp⟩)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
@[simp] lemma characteristicFromDisk_value
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (x : closedBall (0 : Fin 2 → ℝ) 1) :
    characteristicFromDisk Γ C o e x.val = fundamentalProjection Γ C o (e x) :=
  dite_eq_left x.property

/-- On the original normal center data the off-disk extension is the original qK(o). -/
lemma characteristicFromDisk_original_extension (ho : o ∈ interior C)
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o) :
    characteristicFromDisk Γ C o e = fun x =>
      if hx : x ∈ closedBall 0 1 then fundamentalProjection Γ C o (e ⟨x, hx⟩)
        else fundamentalProjection Γ C o
          ⟨o, interior_subset (center_interior_fundamentalDomain Γ C o ho)⟩ := by
  have hO : o ∈ fundamentalDomain Γ C o :=
    interior_subset (center_interior_fundamentalDomain Γ C o ho)
  funext x
  simp only [characteristicFromDisk, dite_eq_left hO]

lemma characteristicFromDisk_spec (hInv : Invariant Γ C) (hc : IsClosed C)
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) :
    ContinuousOn (characteristicFromDisk Γ C o e) (closedBall 0 1) ∧
      BijOn (characteristicFromDisk Γ C o e) (ball 0 1) (fundamentalSkeleton Γ C o)ᶜ ∧
      MapsTo (characteristicFromDisk Γ C o e) (sphere 0 1) (fundamentalSkeleton Γ C o) ∧
      characteristicFromDisk Γ C o e '' closedBall 0 1 = univ := by
  let q := fundamentalProjection Γ C o
  have hχ (x : Fin 2 → ℝ) (hx : x ∈ closedBall 0 1) :
      characteristicFromDisk Γ C o e x = q (e ⟨x, hx⟩) :=
    characteristicFromDisk_value Γ C o e ⟨x, hx⟩
  have hd := fundamental_interior_frontier_disjoint Γ C o hc
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((continuous_fundamentalProjection Γ C o).comp e.continuous).congr
      (fun x => (hχ x x.property).symm)
  · intro x hx
    rw [hχ x (ball_subset_closedBall hx)]
    intro hb
    obtain ⟨w, hw, he⟩ := hb
    exact hd.le_bot ⟨⟨e ⟨x, ball_subset_closedBall hx⟩, (hI _).mpr hx, rfl⟩,
      w, hw, congrArg Subtype.val he⟩
  · intro x hx y hy he
    rw [hχ x (ball_subset_closedBall hx), hχ y (ball_subset_closedBall hy)] at he
    have hxy : e ⟨x, ball_subset_closedBall hx⟩ = e ⟨y, ball_subset_closedBall hy⟩ := by
      apply Subtype.ext
      exact interior_dirichlet_projection_fiber Γ o _ _
        (interior_mono inter_subset_left ((hI _).mpr hx))
        (e ⟨y, ball_subset_closedBall hy⟩).property.1 (congrArg Subtype.val he)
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
    have hxI : x.val ∈ ball 0 1 := (hI x).mp (by
      simpa only [x, e.apply_symm_apply] using hzI)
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

/-- The retained map defines the genuine single-disk attachment to the original B₁. -/
def liftedAttachment (hInv : Invariant Γ C) (hc : IsClosed C)
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) :
    RationalSingleDisk.Attachment (Space Γ C) (fundamentalSkeleton Γ C o) where
  characteristic := characteristicFromDisk Γ C o e
  continuous := (characteristicFromDisk_spec Γ C o hInv hc e hI hF).1
  interior_bijective := (characteristicFromDisk_spec Γ C o hInv hc e hI hF).2.1
  boundary_maps := (characteristicFromDisk_spec Γ C o hInv hc e hI hF).2.2.1
  covers := (characteristicFromDisk_spec Γ C o hInv hc e hI hF).2.2.2

/-- One choice of the disk gives the characteristic map, the old low cells, and this 2-map. -/
theorem exists_lifted_absoluteCW_at_model (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hQ : IsCompact (imageDomain Γ C)) {ι : Type*} [Fintype ι]
    (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f) :
    ∃ e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o,
      (∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1) ∧
      (∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) ∧
      ∃ c : CWComplex (univ : Set (Space Γ C)),
        @RelCWComplex.Finite (Space Γ C) _ univ ∅
          (@CWComplex.instRelCWComplex _ _ univ c) ∧
        Nat.card (c.cell 0) = (actualVertexValues Γ C o f).card ∧
        Nat.card (c.cell 1) = (projectedFaceSets Γ C o f).card ∧
        Nat.card (c.cell 2) = 1 ∧
        (∀ n : ℕ, 3 ≤ n → IsEmpty (c.cell n)) ∧
        ∃ (v : ActualVertex Γ C o f ≃ c.cell 0)
          (a : ProjectedFace Γ C o f ≃ c.cell 1) (k : c.cell 2),
          (∀ z, c.map 0 (v z) ![] = z.val) ∧
          (∀ z (t : I), c.map 1 (a z) ![2 * (t : ℝ) - 1] =
            actualNativeArc Γ C o f hcompact hmodel z t) ∧
          ∀ x, c.map 2 k x = characteristicFromDisk Γ C o e x := by
  obtain ⟨e, hI, hF⟩ := exists_fundamental_disk_homeomorph Γ C o hInv hconv ho hQ
  obtain ⟨hχ, hb, hs, hcover⟩ := characteristicFromDisk_spec Γ C o hInv hc e hI hF
  let b := actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc
  have hfB := actualCompactConvexBoundaryCW_finite Γ C o f hcompact hmodel hInv hc
  have hfinite (n : ℕ) : Finite (b.cell n) := by
    let : CWComplex (fundamentalSkeleton Γ C o) := b
    let : RelCWComplex.Finite (fundamentalSkeleton Γ C o) := hfB
    exact RelCWComplex.FiniteType.finite_cell n
  have hdim (n : ℕ) (hn : 2 ≤ n) : IsEmpty (b.cell n) :=
    actualCompactConvexBoundaryCW_no_higher Γ C o f hcompact hmodel hInv hc n hn
  let χ := characteristicFromDisk Γ C o e
  let c := extendOneTwoCell (fundamentalSkeleton Γ C o) b hfinite hdim χ hχ hb hs hcover
  have hcard := actualCompactConvexBoundaryCW_card Γ C o f hcompact hmodel hInv hc
  refine ⟨e, hI, hF, c, extendOneTwoCell_finite _ _ _ _ _ _ _ _ _, ?_, ?_, ?_,
    extendOneTwoCell_no_higher _ _ _ _ _ _ _ _ _, ?_⟩
  · exact (extendOneTwoCell_card _ b hfinite hdim χ hχ hb hs hcover 0).trans hcard.1
  · exact (extendOneTwoCell_card _ b hfinite hdim χ hχ hb hs hcover 1).trans hcard.2
  · have : IsEmpty (b.cell 2) := hdim 2 le_rfl
    simpa using extendOneTwoCell_card _ b hfinite hdim χ hχ hb hs hcover 2
  · refine ⟨extendOneTwoCell_lowEquiv _ b hfinite hdim χ hχ hb hs hcover 0 (by decide),
      extendOneTwoCell_lowEquiv _ b hfinite hdim χ hχ hb hs hcover 1 (by decide),
      Sum.inr ⟨⟨rfl⟩⟩, ?_, ?_, ?_⟩
    · exact actualCompactConvexBoundaryCW_vertex Γ C o f hcompact hmodel hInv hc
    · exact actualCompactConvexBoundaryCW_native Γ C o f hcompact hmodel hInv hc
    · intro x
      rfl

/-- Actual native graph data on the same B₁, with the original quotient arcs. -/
def actualBoundaryGraph (hInv : Invariant Γ C) (hc : IsClosed C)
    {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f) :
    RationalNativeGraph.Data (Space Γ C) (ActualVertex Γ C o f) (ProjectedFace Γ C o f) where
  carrier := fundamentalSkeleton Γ C o
  vertex := Subtype.val
  arc := actualNativeArc Γ C o f hcompact hmodel
  vertex_injective := Subtype.val_injective
  arc_continuous := actualNativeArc_continuous Γ C o f hcompact hmodel
  endpoints := actualNativeArc_endpoints Γ C o f hcompact hmodel
  fibers := fun i j a b hb0 hb1 h =>
    actualNativeArc_fibers Γ C o f hcompact hmodel hInv hc i j a b ⟨hb0, hb1⟩ h
  avoids := fun j t ht0 ht1 =>
    actualNativeArc_avoids_vertices Γ C o f hcompact hmodel hInv hc j t ⟨ht0, ht1⟩
  cover := actualNativeArcs_cover Γ C o f hcompact hmodel

/-- At the retained configuration the equivalence uses the original χ, not a new boundary map. -/
def actualSecondKernelEquiv (hInv : Invariant Γ C) (hc : IsClosed C)
    {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) :
    RationalHomology.group (Space Γ C) 2 ≃ₗ[ℚ] LinearMap.ker
      (RationalSingleDisk.scalarBoundaryOperator
        (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
        (liftedAttachment Γ C o hInv hc e hI hF)) := by
  letI : TopologicalSpace (ProjectedFace Γ C o f) := ⊥
  letI : DiscreteTopology (ProjectedFace Γ C o f) := ⟨rfl⟩
  exact RationalSingleDisk.secondScalarKernelEquiv
    (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
    (liftedAttachment Γ C o hInv hc e hI hF)

/-- A genuine bound for the original quotient, without any attaching-degree premise. -/
theorem compactConvex_second_finrank_le_one (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    Module.finrank ℚ (RationalHomology.group (Space Γ C) 2) ≤ 1 := by
  obtain ⟨G, P, hG, hcut, f, hmodel, hstrict⟩ :=
    exists_fundamental_affine_region Γ C o hInv hc hconv ho hgeo hQ
  have hcompact : IsCompact (affineRegion f) :=
    hmodel ▸ (fundamentalDomain_compact Γ C o hInv hQ).image continuous_klein
  obtain ⟨e, hI, hF⟩ := exists_fundamental_disk_homeomorph Γ C o hInv hconv ho hQ
  let : TopologicalSpace (ProjectedFace Γ C o f) := ⊥
  let : DiscreteTopology (ProjectedFace Γ C o f) := ⟨rfl⟩
  exact RationalSingleDisk.second_finrank_le_one
    (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
    (liftedAttachment Γ C o hInv hc e hI hF)

end WP.Geometry.HyperbolicModel.ConvexDomain
