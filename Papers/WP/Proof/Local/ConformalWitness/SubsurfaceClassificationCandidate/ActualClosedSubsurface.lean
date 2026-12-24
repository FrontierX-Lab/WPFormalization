import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.Specification
import Papers.WP.Proof.Local.ConformalWitness.EmbeddedHalfBoundary.PhysicalBoundary
import Papers.WP.Proof.Geometry.ActualCompactConvexBoundaryPairClassification
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualCharts
import Papers.WP.Proof.Geometry.ActualCoreRationalH0

/-! A boundaryless compact subsurface is the whole actual connected
quotient. The verified compact convex classification then uses the
entire hyperbolic plane as its original upstairs domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups Manifold

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Topology.StandardOrientable LeanEval.Topology.ClassificationOfSurfaces
open WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary WP.V5.Stage1.CollarInjectivity
open WP.Geometry.HyperbolicCusps

/-- Exact compact subsurface classification for the empty intrinsic
boundary case, on the same original quotient and supplied atlas. -/
theorem compact_subsurface_classification_of_empty_boundary
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) [ConnectedSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K]
    (hEmpty : ModelWithCorners.boundary (I := 𝓡∂ 2) K = ∅) :
    ∃ g b : ℕ, Nonempty (PairModel K (ModelWithCorners.boundary (I := 𝓡∂ 2) K) g b) := by
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Γ) := orbitCharts Γ
  have hEq := intrinsic_boundary_eq_frontier K
  have hFront : frontier K = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    let x : K := ⟨z,hK.isClosed.frontier_subset hz⟩
    have hx : x ∈ ModelWithCorners.boundary (I := 𝓡∂ 2) K := by
      rw [hEq]
      exact hz
    rw [hEmpty] at hx
    exact hx
  let : PathConnectedSpace (OrbitSurface Γ) := pathConnectedSpace_actualOrbitSurface Γ
  have hKU : K = univ := by
    rcases frontier_eq_empty_iff.mp hFront with hk | hk
    · obtain ⟨x⟩ := (inferInstance : Nonempty K)
      exact ((hk ▸ x.property) : x.val ∈ (∅ : Set (OrbitSurface Γ))).elim
    · exact hk
  have hImage : imageDomain Γ (univ : Set ℍ) = K := (imageDomain_univ Γ).trans hKU.symm
  have hQ : IsCompact (imageDomain Γ (univ : Set ℍ)) := hImage.symm ▸ hK
  let e : K ≃ₜ Space Γ (univ : Set ℍ) := Homeomorph.setCongr hImage.symm
  have hB : boundary Γ (univ : Set ℍ) = ∅ := by
    simp only [ConvexDomain.boundary,imageDomain_univ,frontier_univ,preimage_empty]
  have hPair := compactConvex_hasBoundaryPairRepresentative Γ (univ : Set ℍ) (⟨Complex.I,by norm_num⟩ : ℍ)
    (univInvariant Γ) isClosed_univ univGeodesicallyConvex (by simp)
    univLocallyGeodesicBoundary hQ
  rcases hPair with ⟨S,_,_⟩ | ⟨g,b,hValid,S,hS,_⟩
  · exact ⟨0,0,⟨PairModel.ofSphere (e.trans S) hEmpty⟩⟩
  · refine ⟨g,b,⟨PairModel.ofOrientable hValid (e.trans S) (fun x => ?_)⟩⟩
    rw [hEmpty]
    have he := hS (e x)
    rw [hB] at he
    exact he

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
