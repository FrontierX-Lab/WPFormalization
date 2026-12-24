import Papers.WP.Proof.Geometry.ActualCompactConvexClosedBoundaryCycle
import Papers.WP.Proof.Geometry.ActualCompactConvexPhysicalH2Zero
import Papers.WP.Proof.Geometry.CompactConvexSurfaceBoundaryCharts
import Papers.WP.Proof.Topology.RationalRelativeDiskEulerStep

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open CategoryTheory CategoryTheory.Limits Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

include hInv hc hconv ho hgeo hcompact hmodel hcenter in
/-- The true frontier map on native H1 is zero for an empty physical boundary. -/
lemma closed_frontierProjection_H1_zero
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
    (hB : boundary Γ C = ∅) :
    RationalHomology.map (frontierProjection Γ C o f hcompact hmodel hInv hc) 1 = 0 := by
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨a, ha⟩ := actualFrontierCycle_spans Γ C o f hcompact hmodel (klein o) hcenter e hF x
  rw [← ha, map_smul,
    closed_frontierProjection_cycle_zero Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter hB, smul_zero]
  rfl

include hInv hc hconv ho hgeo hcompact hmodel hcenter in
/-- This is the old scalar operator of this exact e and its actual characteristic map. -/
lemma closed_scalarBoundaryOperator_zero_at_model
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
    (hB : boundary Γ C = ∅) :
    RationalSingleDisk.scalarBoundaryOperator
      (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
      (liftedAttachment Γ C o hInv hc e hI hF) = 0 := by
  have hzero := closed_frontierProjection_H1_zero Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter e hF hB
  unfold RationalSingleDisk.scalarBoundaryOperator
  rw [attaching_homology_frontierProjection Γ C o f hcompact hmodel hInv hc e hI hF,
    hzero, Limits.comp_zero]
  rfl

include hInv hc hconv ho hgeo hcompact hmodel hcenter in
/-- The original native H2 is the whole rational scalar kernel in the closed case.
No positive normalization of the old arbitrary sphere coordinate is asserted. -/
def closedH2EquivAtModel
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
    (hB : boundary Γ C = ∅) : RationalHomology.group (Space Γ C) 2 ≃ₗ[ℚ] ℚ := by
  let T := RationalSingleDisk.scalarBoundaryOperator
    (actualBoundaryGraph Γ C o hInv hc f hcompact hmodel)
    (liftedAttachment Γ C o hInv hc e hI hF)
  have hT : T = 0 := closed_scalarBoundaryOperator_zero_at_model Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter e hI hF hB
  let k : LinearMap.ker T ≃ₗ[ℚ] ℚ :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a, by change T a = 0; rw [hT]; rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (actualSecondKernelEquiv Γ C o hInv hc f hcompact hmodel e hI hF).trans k

include hInv hc hconv ho hgeo hQ in
/-- Ordinary geometric data construct the same f, disk map and native H2 equivalence. -/
theorem compactConvex_closed_H2_equiv (hB : boundary Γ C = ∅) :
    Nonempty (RationalHomology.group (Space Γ C) 2 ≃ₗ[ℚ] ℚ) := by
  obtain ⟨G, P, _, _, f, hmodel, _⟩ :=
    exists_fundamental_affine_region Γ C o hInv hc hconv ho hgeo hQ
  have hcompact : IsCompact (affineRegion f) :=
    hmodel ▸ (fundamentalDomain_compact Γ C o hInv hQ).image continuous_klein
  have hcenter : klein o ∈ interior (affineRegion f) := by
    rw [← hmodel]
    change o ∈ klein ⁻¹' interior (klein '' fundamentalDomain Γ C o)
    rw [preimage_interior_klein_image]
    exact center_interior_fundamentalDomain Γ C o ho
  obtain ⟨e, hI, hF, _⟩ := exists_lifted_absoluteCW_at_model Γ C o hInv hc hconv ho hQ
    f hcompact hmodel
  exact ⟨closedH2EquivAtModel Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter e hI hF hB⟩

include hInv hc hconv ho hgeo hQ in
theorem compactConvex_closed_H2_finrank (hB : boundary Γ C = ∅) :
    Module.finrank ℚ (RationalHomology.group (Space Γ C) 2) = 1 := by
  obtain ⟨e⟩ := compactConvex_closed_H2_equiv Γ C o hInv hc hconv ho hgeo hQ hB
  rw [e.finrank_eq]
  exact Module.finrank_self ℚ

open Classical in
include hInv hc hconv ho hgeo hQ in
/-- Both physical-boundary branches refer to the same genuine native singular H2. -/
theorem compactConvex_H2_finrank_dichotomy :
    Module.finrank ℚ (RationalHomology.group (Space Γ C) 2) =
      if (boundary Γ C).Nonempty then 0 else 1 := by
  classical
  split_ifs with hB
  · exact compactConvex_physical_H2_finrank Γ C o hInv hc hconv ho hgeo hQ hB
  · exact compactConvex_closed_H2_finrank Γ C o hInv hc hconv ho hgeo hQ
      (Set.not_nonempty_iff_eq_empty.mp hB)

open Classical in
include hInv hc hconv ho hgeo hQ in
/-- The true Betti Euler characteristic keeps the closed H2 term; no genus is defined. -/
theorem compactConvex_bettiEuler_H1_dichotomy :
    RationalRelativeDisk.bettiEuler (Space Γ C) =
      (if (boundary Γ C).Nonempty then (1 : ℤ) else 2) -
        Module.finrank ℚ (RationalHomology.group (Space Γ C) 1) := by
  classical
  unfold RationalRelativeDisk.bettiEuler
  rw [finrank_compactConvexRationalH0 Γ C o hInv hconv ho hQ,
    compactConvex_H2_finrank_dichotomy Γ C o hInv hc hconv ho hgeo hQ]
  split_ifs <;> push_cast <;> ring

end WP.Geometry.HyperbolicModel.ConvexDomain
