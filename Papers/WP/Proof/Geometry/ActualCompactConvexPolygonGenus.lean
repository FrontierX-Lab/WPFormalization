import Papers.WP.Proof.Geometry.ActualCompactConvexBoundaryPairClassification
import Papers.WP.Proof.Topology.StandardOrientableGenus

/-! Actual polygon-genus of the same compact convex quotient with its same physical boundary. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Topology
open LeanEval.Topology.ClassificationOfSurfaces

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (hI : (interior C).Nonempty)
variable (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))

/-- The boundary number is the cardinal of actual connected components of the original boundary. -/
def compactBoundaryCount : ℕ := Nat.card (ConnectedComponents (boundary Γ C))

include hInv hc hconv hI hgeo hQ in
/-- The old compact producer builds the actual geometric pair; the center is internal. -/
theorem exists_compact_standard_pair :
    ∃ g b : ℕ, Nonempty (StandardOrientable.PairModel (Space Γ C) (boundary Γ C) g b) := by
  have h := compactConvex_hasBoundaryPairRepresentative Γ C hI.choose hInv hc hconv
    hI.choose_spec hgeo hQ
  rcases h with ⟨e, hB, _⟩ | ⟨g, b, hv, e, he, _⟩
  · exact ⟨0, 0, ⟨StandardOrientable.PairModel.ofSphere e hB⟩⟩
  · exact ⟨g, b, ⟨StandardOrientable.PairModel.ofOrientable hv e he⟩⟩

/-- Choice is from an already proved actual pair representation, never from an Euler formula. -/
def compactStandardPairData :
    Σ g : ℕ, Σ b : ℕ, StandardOrientable.PairModel (Space Γ C) (boundary Γ C) g b := by
  let h := exists_compact_standard_pair Γ C hInv hc hconv hI hgeo hQ
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.some⟩

/-- The genus is the original standard polygon parameter of that genuine geometric pair. -/
def compactPolygonGenus : ℕ :=
  (compactStandardPairData Γ C hInv hc hconv hI hgeo hQ).1

/-- The same actual pair, now indexed by the actual boundary component number. -/
def compactStandardPairModel :
    StandardOrientable.PairModel (Space Γ C) (boundary Γ C)
      (compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ) (compactBoundaryCount Γ C) := by
  let D := compactStandardPairData Γ C hInv hc hconv hI hgeo hQ
  have hb : compactBoundaryCount Γ C = D.2.1 := D.2.2.boundary_components_card
  change StandardOrientable.PairModel (Space Γ C) (boundary Γ C) D.1 (compactBoundaryCount Γ C)
  rw [hb]
  exact D.2.2

/-- The actual geometric genus exists without any wanted genus or homeomorphism premise. -/
theorem compact_has_polygon_genus :
    StandardOrientable.HasPolygonGenus (Space Γ C) (boundary Γ C)
      (compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ) :=
  ⟨compactBoundaryCount Γ C, ⟨compactStandardPairModel Γ C hInv hc hconv hI hgeo hQ⟩⟩

/-- Finiteness of components of each literal standard boundary, including the empty sphere. -/
theorem standard_boundary_components_finite (g b : ℕ) :
    Finite (ConnectedComponents (StandardOrientable.boundary g b)) := by
  cases g with
  | zero =>
      cases b with
      | zero =>
          have : IsEmpty (ConnectedComponents (StandardOrientable.boundary 0 0)) := by
            change IsEmpty (ConnectedComponents (∅ : Set (StandardOrientable.model 0 0)))
            exact ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
          infer_instance
      | succ b =>
          exact Finite.of_equiv (Fin (b + 1))
            (CanonicalOrientableBoundary.freeSideComponentsEquiv 0 (b + 1) (by omega)).symm
  | succ g =>
      exact Finite.of_equiv (Fin b)
        (CanonicalOrientableBoundary.freeSideComponentsEquiv (g + 1) b (by omega)).symm

include hInv hc hconv hI hgeo hQ in
/-- The original actual boundary has finitely many genuine connected components. -/
theorem compact_boundary_components_finite : Finite (ConnectedComponents (boundary Γ C)) := by
  let E := compactStandardPairModel Γ C hInv hc hconv hI hgeo hQ
  have := standard_boundary_components_finite
    (compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ) (compactBoundaryCount Γ C)
  exact Finite.of_equiv _ E.boundaryComponentsEquiv.symm

/-- Any actual pair representation of this same Q and boundary has these same two parameters. -/
theorem compact_geometric_parameters_unique {g b : ℕ}
    (E : StandardOrientable.PairModel (Space Γ C) (boundary Γ C) g b) :
    g = compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ ∧ b = compactBoundaryCount Γ C :=
  StandardOrientable.parameters_unique E (compactStandardPairModel Γ C hInv hc hconv hI hgeo hQ)

/-- The actual polygon-genus is independent of which geometric standard pair is exhibited. -/
theorem compact_polygon_genus_unique {g : ℕ}
    (h : StandardOrientable.HasPolygonGenus (Space Γ C) (boundary Γ C) g) :
    g = compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ :=
  StandardOrientable.polygon_genus_unique h (compact_has_polygon_genus Γ C hInv hc hconv hI hgeo hQ)

end WP.Geometry.HyperbolicModel.ConvexDomain
