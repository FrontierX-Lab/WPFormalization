import Papers.WP.Proof.Geometry.CompactConvexProjectedNativeArcs
import Papers.WP.Proof.Geometry.FiniteNativeGraphCW

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Topology.FiniteNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hInv : Invariant Γ C) (hc : IsClosed C)

/-- A genuine finite classical CW on the original projected full frontier of K.
Its zero values and one-cell arcs are the actual geometric vertices and native qK arcs. -/
@[instance_reducible]
def actualCompactConvexBoundaryCW : CWComplex (fundamentalSkeleton Γ C o) :=
  finiteNativeGraphCW (fundamentalSkeleton Γ C o)
    (Subtype.val : ActualVertex Γ C o f → Space Γ C)
    (actualNativeArc Γ C o f hcompact hmodel) Subtype.val_injective
    (actualNativeArc_continuous Γ C o f hcompact hmodel)
    (actualNativeArc_endpoints Γ C o f hcompact hmodel)
    (fun i j s t ht0 ht1 he => actualNativeArc_fibers Γ C o f hcompact hmodel hInv hc
      i j s t ⟨ht0, ht1⟩ he)
    (fun j t ht0 ht1 => actualNativeArc_avoids_vertices Γ C o f hcompact hmodel hInv hc
      j t ⟨ht0, ht1⟩)
    (actualNativeArcs_cover Γ C o f hcompact hmodel)

theorem actualCompactConvexBoundaryCW_finite :
    let _ : CWComplex (fundamentalSkeleton Γ C o) :=
      actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc
    RelCWComplex.Finite (fundamentalSkeleton Γ C o) := by
  exact finiteNativeGraphCW_finite _ _ _ _ _ _ _ _ _

/-- Counts of the genuine projected extreme vertices and genuine distinct projected faces.
Duplicate seam images are identified; no area, genus, or Euler number is defined by these counts. -/
theorem actualCompactConvexBoundaryCW_card :
    Nat.card ((actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc).cell 0) =
        (actualVertexValues Γ C o f).card ∧
      Nat.card ((actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc).cell 1) =
        (projectedFaceSets Γ C o f).card := by
  change Nat.card (ActualVertex Γ C o f) = _ ∧ Nat.card (ProjectedFace Γ C o f) = _
  constructor <;> rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem actualCompactConvexBoundaryCW_no_higher (n : ℕ) (hn : 2 ≤ n) :
    IsEmpty ((actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc).cell n) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change IsEmpty PEmpty
  infer_instance

/-- The maxnorm closed-I characteristic parameter is literally the actual qK native arc. -/
theorem actualCompactConvexBoundaryCW_native (j : ProjectedFace Γ C o f) (t : unitInterval) :
    (actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc).map 1 j
      ![2 * (t : ℝ) - 1] =
        fundamentalProjection Γ C o (nativeFaceArc Γ C o f hcompact hmodel
          (projectedFaceRep Γ C o f j) t) := by
  exact finiteNativeGraphCW_native _ _ _ _ _ _ _ _ _ j t

/-- The zero characteristic maps are the same actual Q values, including shared endpoints. -/
theorem actualCompactConvexBoundaryCW_vertex (v : ActualVertex Γ C o f) :
    (actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc).map 0 v ![] = v.val := rfl


/-- Normal compact-domain data construct the finite native boundary CW on the SAME
K/Q/qK as the existing relative two-cell. Finite faces, fibers, and pairing are not inputs. -/
theorem exists_actual_compact_convex_boundary_CW_at_center
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    ∃ (G : Finset Γ) (P : Finset SL(2, ℝ)) (f : (G ⊕ P) → ℂ →ᴬ[ℝ] ℝ),
      ∃ (hcompact : IsCompact (affineRegion f))
        (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f),
        1 ∉ G ∧ fundamentalDomain Γ C o = C ∩ finiteDirichletRegion Γ o G ∧
        (∀ i, f i (klein o) < 0) ∧
        ∃ c : CWComplex (fundamentalSkeleton Γ C o),
          c = actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc ∧
          (let _ : CWComplex (fundamentalSkeleton Γ C o) := c;
            RelCWComplex.Finite (fundamentalSkeleton Γ C o)) ∧
          Nat.card (c.cell 0) = (actualVertexValues Γ C o f).card ∧
          Nat.card (c.cell 1) = (projectedFaceSets Γ C o f).card ∧
          ∀ n : ℕ, 2 ≤ n → IsEmpty (c.cell n) := by
  obtain ⟨G, P, hG, hcut, f, hmodel, hstrict⟩ :=
    exists_fundamental_affine_region Γ C o hInv hc hconv ho hgeo hQ
  have hcompact : IsCompact (affineRegion f) :=
    hmodel ▸ (fundamentalDomain_compact Γ C o hInv hQ).image continuous_klein
  refine ⟨G, P, f, hcompact, hmodel, hG, hcut, hstrict,
    actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc, rfl,
    actualCompactConvexBoundaryCW_finite Γ C o f hcompact hmodel hInv hc,
    (actualCompactConvexBoundaryCW_card Γ C o f hcompact hmodel hInv hc).1,
    (actualCompactConvexBoundaryCW_card Γ C o f hcompact hmodel hInv hc).2,
    actualCompactConvexBoundaryCW_no_higher Γ C o f hcompact hmodel hInv hc⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
