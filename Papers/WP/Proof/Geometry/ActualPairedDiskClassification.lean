import Papers.WP.Proof.Geometry.FiniteSideMatchingRealization
import Papers.WP.Proof.Geometry.ActualFinitePairedDiskPresentation
import Papers.WP.Proof.Geometry.ActualCompactConvexHomologyDichotomy

/-!
The finite classifier is applied to the same actual compact convex quotient, using precisely
the partial seam matching and the standard disk homeomorphism already constructed for it.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Topology.StandardPolygonDisk

open PartialMatchingClassification

theorem standardDiskArc_eq_matchingArc {n : ℕ} (M : FiniteSideMatching n)
    (i : Fin n) (t : unitInterval) : standardDiskArc n i t = (M).arc i t := by
  apply Subtype.ext
  change (AddCircle.homeomorphCircle one_ne_zero
    ((((i.val : ℝ) + t) / n : ℝ) : AddCircle (1 : ℝ))).val =
      (Real.fourierChar (((i.val : ℝ) + t) / n) : ℂ)
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rfl

end WP.Topology.StandardPolygonDisk

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology.PartialMatchingClassification WP.Topology.StandardPolygonDisk
open LeanEval.Topology.ClassificationOfSurfaces

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)

section AtModel

variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

/-- This involution is the original geometric mate on the original ordered side labels. -/
def actualFiniteSideMatching : FiniteSideMatching (affineVertices f).card where
  mate := actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
  involutive := actualPartialMateMap_involutive Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter

local notation "n" => Finset.card (affineVertices f)
local notation "S" => actualSeamSet Γ C o f hcompact hcenter
local notation "τ" => actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
local notation "M" => actualFiniteSideMatching Γ C o hInv hc hconv ho hgeo
  f hcompact hmodel hcenter

theorem actual_seam_iff_mate_ne (i : Fin n) : i ∈ S ↔ τ i ≠ i := by
  constructor
  · intro hi
    exact (actualPartialMate_seam Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter i hi).2
  · intro hi
    by_contra h
    exact hi (actualPartialMate_physical Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter i h)

/-- The independently defined disk relation agrees pointwise, with no extra identifications. -/
theorem actual_matching_relation_iff (x y : closedBall (0 : ℂ) 1) :
    (M).relation x y ↔ pairedDiskRelation n S τ x y := by
  constructor
  · rintro ⟨i, hi, t, hx, hy⟩
    refine ⟨i, (actual_seam_iff_mate_ne Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter i).mpr hi, t, ?_, ?_⟩
    · rw [standardDiskArc_eq_matchingArc M]
      exact hx
    · rw [standardDiskArc_eq_matchingArc M]
      exact hy
  · rintro ⟨i, hi, t, hx, hy⟩
    refine ⟨i, (actual_seam_iff_mate_ne Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter i).mp hi, t, ?_, ?_⟩
    · rw [standardDiskArc_eq_matchingArc M] at hx
      exact hx
    · rw [standardDiskArc_eq_matchingArc M] at hy
      exact hy

/-- Identity on the same standard disk descends to the same partial seam quotient. -/
def actualMatchingRelationHomeomorph : Quot (M).relation ≃ₜ PairedDisk n S τ :=
  Homeomorph.Quot.congrRight
    (actual_matching_relation_iff Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter)

omit [Fintype ι] in
include hcompact hcenter in
theorem actual_matching_side_count_pos [Finite ι] : 0 < n := by
  let : Fintype ι := Fintype.ofFinite ι
  have h := three_le_affineVertices f hcompact (klein o) hcenter
  omega

variable (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
variable (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
variable (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)

/-- The classifier's literal finite-cyclic realization is homeomorphic to the original Q. -/
def actualFiniteCyclicRealizationHomeomorph :
    (M).presentation.PolygonalRealization
      ((M).presentation_valid (actual_matching_side_count_pos o f hcompact hcenter)) ≃ₜ
        Space Γ C :=
  ((M).presentationRealizationHomeomorph
    (actual_matching_side_count_pos o f hcompact hcenter)).trans
      ((actualMatchingRelationHomeomorph Γ C o hInv hc hconv ho hgeo
        f hcompact hmodel hcenter).trans
          (actualPairedDiskHomeomorph Γ C o hInv hc f hcompact hmodel hcenter
            hconv ho hgeo e hF hI))

/-- The whole-disk triangle uses the same original qK, affine correction, and parameter map. -/
theorem actualFiniteCyclicRealizationHomeomorph_mk
    (x : (M).presentation.PolygonalPreRealization) :
    actualFiniteCyclicRealizationHomeomorph Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter e hF hI
        ((M).presentation.polygonalMk
          ((M).presentation_valid (actual_matching_side_count_pos o f hcompact hcenter)) x) =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF
        ((M).carrierHomeomorph
          (FiniteCyclicPresentation.ofOneFaceWordPreHomeomorph (M).word x)) := rfl

omit [Fintype ι] in
include hInv hc hconv ho hgeo hcompact hmodel hcenter e hF hI in
/-- Exact canonical trichotomy for the same Q at the retained actual finite configuration. -/
theorem actualQuotient_hasEvalRepresentative_at_model [Finite ι] :
    Nonempty (Space Γ C ≃ₜ SphereRepresentative) ∨
      ∃ p b,
        ((1 ≤ p ∨ 1 ≤ b) ∧ Nonempty (Space Γ C ≃ₜ Quot (OrientableRel p b))) ∨
          (1 ≤ p ∧ Nonempty (Space Γ C ≃ₜ Quot (NonOrientableRel p b))) := by
  let : Fintype ι := Fintype.ofFinite ι
  let E := (actualFiniteCyclicRealizationHomeomorph Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter e hF hI).symm
  rcases (M).presentation.hasEvalRepresentative
      ((M).presentation_valid (actual_matching_side_count_pos o f hcompact hcenter))
      (M).presentation_connected with hs | ⟨p, b, hp | hn⟩
  · exact Or.inl (hs.map fun h => E.trans h)
  · exact Or.inr ⟨p, b, Or.inl ⟨hp.1, hp.2.map fun h => E.trans h⟩⟩
  · exact Or.inr ⟨p, b, Or.inr ⟨hn.1, hn.2.map fun h => E.trans h⟩⟩

end AtModel

include hInv hc hconv ho hgeo in
/-- Normal compact geometric data construct the configuration and the canonical trichotomy. -/
theorem compactConvex_hasEvalRepresentative (hQ : IsCompact (imageDomain Γ C)) :
    Nonempty (Space Γ C ≃ₜ SphereRepresentative) ∨
      ∃ p b,
        ((1 ≤ p ∨ 1 ≤ b) ∧ Nonempty (Space Γ C ≃ₜ Quot (OrientableRel p b))) ∨
          (1 ≤ p ∧ Nonempty (Space Γ C ≃ₜ Quot (NonOrientableRel p b))) := by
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
  exact actualQuotient_hasEvalRepresentative_at_model Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter e hF hI

end WP.Geometry.HyperbolicModel.ConvexDomain
