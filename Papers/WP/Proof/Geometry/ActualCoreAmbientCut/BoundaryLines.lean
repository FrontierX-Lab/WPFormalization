import Papers.WP.Proof.Geometry.ActualCoreAmbientBoundary.Contact
import Papers.WP.Proof.Geometry.ActualCarrierNative.Core

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientCut
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open Axial ConvexDomain FiniteCut

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local notation "K" => CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz

/-- Any two actual core boundary lines that meet up to an original deck
translate coincide after that translate. Distinct native boundary slots
are permitted to project to this SAME ambient geodesic. -/
theorem boundary_lines_eq_of_contact (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (P Q : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C)
    (hQ : range (conjugateAxis Q) ⊆ frontier C)
    (a : l.group) (r t : ℝ) (he : a • conjugateAxis P r = conjugateAxis Q t) :
    range (conjugateAxis ((a : SL(2, ℝ)) * P)) = range (conjugateAxis Q) := by
  let A : SL(2, ℝ) := a
  have hcontact : conjugateAxis (A * P) r = conjugateAxis Q t := by
    simpa only [conjugateAxis, mul_smul, A, Subgroup.smul_def] using he
  by_cases ha : a ∈ K
  · have hnative : (a : SL(2, ℝ)) ∈ Γ := by
      rw [CarrierNative.inheritedLift_group_eq]
      exact ⟨a, ha, rfl⟩
    let b : Γ := ⟨a, hnative⟩
    have hAP := smul_boundaryLine Γ C (CarrierNative.core_invariant B hc l s z hz) P hP b
    exact boundaryLine_eq_of_meet C hgeo (A * P) Q hAP hQ
      ⟨conjugateAxis Q t, ⟨r, hcontact⟩, mem_range_self t⟩
  · let D : Set ℍ := (fun x : ℍ => A⁻¹ • x) ⁻¹' C
    have hpre : interior D = (fun x : ℍ => A⁻¹ • x) ⁻¹' interior C :=
      BoundaryPrimitive.smul_preimage_interior A⁻¹ C
    have hD : GeodesicallyConvex D :=
      geodesicallyConvex_smul_preimage C (CoreCover.coreDomain_convex _) A⁻¹
    have hDI : (interior D).Nonempty := by
      refine ⟨A • o, ?_⟩
      rw [hpre]
      change A⁻¹ • (A • o) ∈ interior C
      simpa only [inv_smul_smul] using ho
    have hdis : Disjoint (interior C) (interior D) := by
      apply Set.disjoint_left.mpr
      intro x hxC hxD
      rw [hpre] at hxD
      have hax : a • (A⁻¹ • x) ∈ interior C := by
        change A • (A⁻¹ • x) ∈ interior C
        simpa only [smul_inv_smul] using hxC
      exact ha (CorePrimitive.deck_mem_of_core_interior_overlap B hc l s z hz a
        (A⁻¹ • x) hxD hax)
    have hPC : range (conjugateAxis P) ⊆ C :=
      hP.trans (CoreCover.coreDomain_closed _).frontier_subset
    have hQC : range (conjugateAxis Q) ⊆ C :=
      hQ.trans (CoreCover.coreDomain_closed _).frontier_subset
    have hAP : range (conjugateAxis (A * P)) ⊆ D := by
      rintro x ⟨w, rfl⟩
      change A⁻¹ • ((A * P) • axis w) ∈ C
      simpa only [mul_smul, inv_smul_smul, conjugateAxis] using hPC (mem_range_self w)
    exact (CoreAmbientBoundary.lines_eq_of_disjoint_interiors C D (CoreCover.coreDomain_convex _) hD
      ⟨o, ho⟩ hDI hdis Q (A * P) hQC hAP t r hcontact).symm

end WP.V5.Stage1.CoreAmbientCut
