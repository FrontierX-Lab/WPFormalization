import Papers.WP.Proof.Geometry.ActualCoreAmbientBoundary.Lines
import Papers.WP.Proof.Geometry.ActualCorePrimitivity.Membership

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open Axial ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "K" => CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz

/-- Any actual ambient deck element identifying two points of the SAME
true core boundary axis is in the true monodromy subgroup. Possible
crossings of two translated core boundaries are ruled out by the proved
convex separation argument, not an assumed ambient simplicity field. -/
theorem deck_mem_of_boundary_axis_contact (o : ℍ) (ho : o ∈ interior C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C)
    (a : l.group) (r t : ℝ) (he : a • conjugateAxis P r = conjugateAxis P t) : a ∈ K := by
  by_contra ha
  let A : SL(2, ℝ) := a
  let D : Set ℍ := (fun x : ℍ => A⁻¹ • x) ⁻¹' C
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
  have hAP : range (conjugateAxis (A * P)) ⊆ D := by
    rintro x ⟨w, rfl⟩
    change A⁻¹ • ((A * P) • axis w) ∈ C
    simpa only [mul_smul, inv_smul_smul, conjugateAxis] using hPC (mem_range_self w)
  have hcontact : conjugateAxis (A * P) r = conjugateAxis P t := by
    simpa only [conjugateAxis, mul_smul, A, Subgroup.smul_def] using he
  have hEq := lines_eq_of_disjoint_interiors C D (CoreCover.coreDomain_convex _) hD
    ⟨o, ho⟩ hDI hdis P (A * P) hPC hAP t r hcontact
  let i : BoundaryWall C := ⟨range (conjugateAxis P), P, rfl, hP⟩
  apply ha
  apply BoundaryPrimitive.deck_mem_of_core_wall_preservation B hc l s z hz o ho i a
  rintro x ⟨w, rfl⟩
  change a • conjugateAxis P w ∈ range (conjugateAxis P)
  rw [hEq]
  exact ⟨w, by simp only [conjugateAxis, mul_smul, A, Subgroup.smul_def]⟩

end WP.V5.Stage1.CoreAmbientBoundary
