import Papers.WP.Proof.Geometry.ActualConvexDomainCanonicalArea
import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.PlaneSet
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWaistSubarc

/-! The area charge of removing a compact disk from an actual bordered cut.
The disk and its frontier are represented in a single injective lift. The
interior part of a boundary-parallel disk costs at most twice the length of
the removed proper arc. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.HyperbolicH1 WP.V5.Stage1.PlaneArea WP.V5.Stage1.QuotientH1

/-- Hyperbolic isoperimetry for a compact region with finite metric boundary
length. Compact coordinate localization gives the Euclidean finiteness
needed by the existing plane theorem. -/
theorem compact_hyperbolic_region_area_le_boundary_length
    (D : Set ℍ) (hD : IsCompact D)
    (hfin : (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier D) ≠ ⊤) :
    (volume : Measure ℍ) D ≤ (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier D) := by
  refine finite_area_plane_set_le_frontier_hausdorff_one D hD.measurableSet
    hD.measure_lt_top.ne ?_
  intro T _hT hpos
  have hrange : T ⊆ range UpperHalfPlane.coe := fun z hz => ⟨⟨z, hpos hz⟩, rfl⟩
  rw [coordinate_frontier_inter_positive_compact D T hrange]
  have hsub : frontier D ⊆ D :=
    frontier_subset_closure.trans hD.isClosed.closure_eq.subset
  have hF : IsCompact (frontier D) := hD.of_isClosed_subset isClosed_frontier hsub
  obtain ⟨r, hr⟩ := hF.isBounded.subset_ball (UpperHalfPlane.mk Complex.I (by simp))
  let F := frontier D ∩ UpperHalfPlane.coe ⁻¹' T
  have hLip := (coe_lipschitzOn_ball (UpperHalfPlane.mk Complex.I (by simp)) r).mono
    (show F ⊆ _ from fun z hz => hr hz.1)
  apply ne_top_of_le_ne_top _ (hLip.hausdorffMeasure_image_le (d := 1) (by norm_num))
  rw [ENNReal.rpow_one]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))

private theorem domain_projection_hausdorff_one_eq
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (base : C) (S : Set ℍ) (hS : S ⊆ C)
    (hm : MeasurableSet S) (hi : InjOn (OrbitSurface.projection Γ) S) :
    (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) (projection Γ C base '' S) =
      (Measure.hausdorffMeasure 1 : Measure ℍ) S := by
  have heq : (Subtype.val ∘ projection Γ C base) '' S = OrbitSurface.projection Γ '' S :=
    (show EqOn (Subtype.val ∘ projection Γ C base) (OrbitSurface.projection Γ) S from
      fun x hx => projection_val_of_mem Γ C base x (hS hx)).image_eq
  have hiso : Isometry (Subtype.val : Space Γ C → OrbitSurface Γ) := isometry_subtype_coe
  have h := hiso.hausdorffMeasure_image (d := 1) (Or.inl (by norm_num))
    (projection Γ C base '' S)
  rw [image_image] at h
  change (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    ((Subtype.val ∘ projection Γ C base) '' S) = _ at h
  rw [heq, projection_hausdorff_one_image Γ S hm hi] at h
  exact h.symm

/-- The canonical area of a compact injected region is bounded by the
actual metric length of any lifted boundary set covering its frontier. -/
theorem canonical_area_disk_le_boundary_length
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (base : C) (hInv : Invariant Γ C) (hc : IsClosed C)
    (D S : Set ℍ) (hD : IsCompact D) (hDC : D ⊆ C) (hSD : S ⊆ D)
    (hfrontier : frontier D ⊆ S) (hS : MeasurableSet S)
    (hfinite : (Measure.hausdorffMeasure 1 : Measure ℍ) S ≠ ⊤)
    (hproj : InjOn (OrbitSurface.projection Γ) D) :
    canonicalArea Γ C (projection Γ C base '' D) ≤
      (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) (projection Γ C base '' S) := by
  have heq : (Subtype.val ∘ projection Γ C base) '' D = OrbitSurface.projection Γ '' D :=
    (show EqOn (Subtype.val ∘ projection Γ C base) (OrbitSurface.projection Γ) D from
      fun x hx => projection_val_of_mem Γ C base x (hDC hx)).image_eq
  rw [canonicalArea_apply Γ C hInv hc, image_image]
  change OrbitSurface.area Γ ((Subtype.val ∘ projection Γ C base) '' D) ≤ _
  rw [heq, OrbitSurface.area_image Γ hD.measurableSet hproj,
    domain_projection_hausdorff_one_eq Γ C base S (hSD.trans hDC) hS (hproj.mono hSD)]
  exact (compact_hyperbolic_region_area_le_boundary_length D hD
    (ne_top_of_le_ne_top hfinite (measure_mono hfrontier))).trans (measure_mono hfrontier)

/-- For a lifted boundary-parallel disk, the only extra perimeter is a
geodesic subarc between the arc endpoints. Hence the disk's actual area on
the canonical bordered surface is at most twice the arc's interior length. -/
theorem canonical_boundary_parallel_disk_area_le_twice_arc
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (base : C) (hInv : Invariant Γ C) (hc : IsClosed C)
    (D : Set ℍ) (hD : IsCompact D) (hDC : D ⊆ C)
    (hproj : InjOn (OrbitSurface.projection Γ) D)
    (p : C(unitInterval, ℍ)) (axis : ℝ → ℍ) (hIso : Isometry axis) {s t : ℝ} (hst : s ≤ t)
    (h₀ : p 0 = axis s) (h₁ : p 1 = axis t)
    (hArc : range p ⊆ D) (hAxis : axis '' Icc s t ⊆ D)
    (hfrontier : frontier D ⊆ range p ∪ axis '' Icc s t)
    (hfinite : (Measure.hausdorffMeasure 1 : Measure ℍ) (range p) ≠ ⊤) :
    canonicalArea Γ C (projection Γ C base '' D) ≤
      2 * (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
        (projection Γ C base '' range p) := by
  let h₁D := (isCompact_range p.continuous).measurableSet
  have h₂D : MeasurableSet (axis '' Icc s t) := (isCompact_Icc.image hIso.continuous).measurableSet
  have hlen := actual_waist_subarc_hausdorff_one_le_arc Γ p (hproj.mono hArc)
    axis hIso hst h₀ h₁ (hproj.mono hAxis)
  rw [projection_hausdorff_one_image Γ _ h₁D (hproj.mono hArc),
    projection_hausdorff_one_image Γ _ h₂D (hproj.mono hAxis)] at hlen
  have hsum := measure_union_le (μ := (Measure.hausdorffMeasure 1 : Measure ℍ))
    (range p) (axis '' Icc s t)
  have hupper := hsum.trans (add_le_add le_rfl hlen)
  have hf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfinite, hfinite⟩) hupper
  have hBD := union_subset hArc hAxis
  exact (canonical_area_disk_le_boundary_length Γ C base hInv hc D _ hD hDC hBD
    hfrontier (h₁D.union h₂D) hf hproj).trans (by
      rw [domain_projection_hausdorff_one_eq Γ C base _ (hBD.trans hDC)
        (h₁D.union h₂D) (hproj.mono hBD),
        domain_projection_hausdorff_one_eq Γ C base _ (hArc.trans hDC) h₁D
          (hproj.mono hArc), two_mul]
      exact hupper)

end WP.Spectral.RelativeGeodesic
