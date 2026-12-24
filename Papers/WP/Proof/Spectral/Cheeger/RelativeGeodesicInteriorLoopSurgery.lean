import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJordanNeighborhood
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRelativeDiskRemoval

/-! The relative interface operation and canonical area charge for
interior Jordan disks of a geometric piece. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Stage1.QuotientH1

/-- The ordinary interior Jordan-disk operation on an actual bordered
piece. It removes the chosen component, never increases the total
relative interface length, and changes the canonical area by at most
the length of that component. -/
theorem remove_interior_jordan_loop_area_le_length
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (base : C) (hInv : Invariant Γ C) (hC : IsClosed C)
    (hConv : Convex ℝ (klein '' C))
    [IsFiniteMeasure (canonicalArea Γ C)]
    (f : ClosedLoop (OrbitSurface Γ)) (d : DiskBoundedBy f)
    (hf : f.trace ⊆ interior (imageDomain Γ C))
    (D : Set (Space Γ C)) (hD : IsOpen D) {ι : Type*} (s : Finset ι)
    (A : ι → Set (Space Γ C))
    (hCompact : ∀ i ∈ s, IsCompact (A i))
    (hConn : ∀ i ∈ s, IsPreconnected (A i))
    (hDisjoint : ∀ i ∈ s, Disjoint (A i) (Subtype.val ⁻¹' f.trace))
    (hCover : frontier D ⊆ (Subtype.val ⁻¹' f.trace) ∪ ⋃ i ∈ s, A i)
    (hFin : (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
      (Subtype.val ⁻¹' f.trace) ≠ ⊤) :
    ∃ E : Set (Space Γ C), IsOpen E ∧
      Disjoint (frontier E) (Subtype.val ⁻¹' f.trace) ∧
      frontier E ⊆ frontier D ∧
      (∀ I : Set (Space Γ C),
        (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) (frontier E ∩ I) ≤
          (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) (frontier D ∩ I)) ∧
      |(canonicalArea Γ C).real E - (canonicalArea Γ C).real D| ≤
        (Measure.hausdorffMeasure 1 : Measure (Space Γ C)).real
          (Subtype.val ⁻¹' f.trace) := by
  let π := OrbitSurface.projection Γ
  obtain ⟨e, hKC, hI, _hP, hFr⟩ :=
    exists_charted_lifted_jordan_disk_in_convex_piece Γ C hInv hC ⟨base, base.property⟩
      hConv f d (hf.trans interior_subset)
  let K := e '' closedBall (0 : ℂ) 1
  let P := π '' K
  let i : Space Γ C → OrbitSurface Γ := Subtype.val
  let J : Set (Space Γ C) := i ⁻¹' f.trace
  let Q : Set (Space Γ C) := i ⁻¹' P
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have hF : frontier K ⊆ K := frontier_subset_closure.trans hK.isClosed.closure_eq.subset
  have hJQ : J ⊆ Q := by
    intro x hx
    exact image_mono hF (hFr.symm.subset hx)
  have hπ := OrbitSurface.continuous_projection Γ
  have hπO := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hPInt : P ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hi : x ∈ interior K
    · exact interior_maximal (image_mono (interior_subset.trans hKC))
        (hπO _ isOpen_interior) ⟨x, hi, rfl⟩
    · exact hf (hFr.subset ⟨x, ⟨subset_closure hx, hi⟩, rfl⟩)
  have hFQ : frontier Q ⊆ J := by
    intro y hy
    have hyP : y.val ∈ frontier P :=
      continuous_subtype_val.frontier_preimage_subset P hy
    have hPC : IsClosed P := (hK.image hπ).isClosed
    obtain ⟨x, hx, hxy⟩ := hPC.closure_eq.subset (frontier_subset_closure hyP)
    have hxF : x ∈ frontier K := by
      refine ⟨subset_closure hx, fun hi => hyP.2 ?_⟩
      exact interior_maximal (image_mono interior_subset) (hπO _ isOpen_interior)
        ⟨x, hi, hxy⟩
    exact hFr.subset ⟨x, hxF, hxy⟩
  obtain ⟨E, hE, hEF, hEA⟩ := remove_interior_projection_disk_of_finite_frontier
    Γ (imageDomain Γ C) (canonicalArea Γ C) e hI hPInt D hD s A hCompact hConn
      (fun j hj => (hDisjoint j hj).mono_right hFQ)
      (hCover.trans (union_subset_union_left _ hJQ))
  change frontier E = frontier D \ Q at hEF
  change |(canonicalArea Γ C).real E - (canonicalArea Γ C).real D| ≤
    (canonicalArea Γ C).real Q at hEA
  have hQProj : Q = projection Γ C base '' K := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, he⟩ := (show y.val ∈ P from hy)
      exact ⟨x, hx, Subtype.ext ((projection_val_of_mem Γ C base x (hKC hx)).trans he)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (projection_val_of_mem Γ C base x (hKC hx)).symm⟩
  have hJProj : J = projection Γ C base '' frontier K := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, he⟩ := hFr.symm.subset (show y.val ∈ f.trace from hy)
      exact ⟨x, hx, Subtype.ext ((projection_val_of_mem Γ C base x (hKC (hF hx))).trans he)⟩
    · rintro ⟨x, hx, rfl⟩
      exact hFr.subset ⟨x, hx, (projection_val_of_mem Γ C base x (hKC (hF hx))).symm⟩
  have hFV : MeasurableSet (frontier K) := isClosed_frontier.measurableSet
  have hL : (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) J =
      (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier K) := by
    have hSet : i '' J = f.trace := by
      dsimp only [J, i]
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr]
      exact hf.trans interior_subset
    have hi : Isometry i := isometry_subtype_coe
    have hIso := hi.hausdorffMeasure_image (d := 1) (Or.inl (by norm_num)) J
    rw [hSet, ← hFr, projection_hausdorff_one_image Γ _ hFV (hI.mono hF)] at hIso
    exact hIso.symm
  have hFinLift : (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier K) ≠ ⊤ :=
    hL ▸ hFin
  have hActualCharge : canonicalArea Γ C Q ≤
      (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) J := by
    rw [hQProj, hJProj]
    exact canonical_area_disk_le_boundary_length Γ C base hInv hC K (frontier K)
      hK hKC hF subset_rfl hFV hFinLift hI
  have hSub : frontier E ⊆ frontier D := hEF ▸ sdiff_subset
  refine ⟨E, hE, ?_, hSub, fun I => measure_mono (inter_subset_inter_left I hSub), ?_⟩
  · rw [hEF]
    exact Set.disjoint_left.mpr (fun _ hx hy => hx.2 (hJQ hy))
  · exact hEA.trans (ENNReal.toReal_mono hFin hActualCharge)

end WP.Spectral.RelativeGeodesic
