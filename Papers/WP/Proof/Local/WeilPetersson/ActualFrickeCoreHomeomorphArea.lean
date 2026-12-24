import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreFunnelCompression
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Geometry.ActualFiniteCutGaussBonnet
import Papers.WP.Proof.Geometry.ActualCoreSingularEulerArea

/-! The area of an actual bordered convex core is the cofinite area of
any actual homeomorphic complete quotient. Both area formulas use the
same rational singular Euler characteristic. -/

noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped MatrixGroups UpperHalfPlane
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge FiniteCut
open WP.Topology WP.Topology.StandardOrientable
open WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Local.ConformalWitness.AnchoredHull

namespace WP.V5.Local.WeilPetersson

private theorem singularEuler_equiv_of_homotopyEquiv {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    singularEuler X = singularEuler Y := by
  unfold singularEuler
  rw [RationalHomology.finrank_eq_of_homotopyEquiv e 0,
    RationalHomology.finrank_eq_of_homotopyEquiv e 1,
    RationalHomology.finrank_eq_of_homotopyEquiv e 2]

/-- The core area uses the true singular homology of the actual
convex-domain quotient. -/
theorem actual_bordered_canonicalArea_eq_singularEuler
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤) :
    (canonicalArea Γ C univ).toReal = -2 * Real.pi * (singularEuler (Space Γ C) : ℝ) := by
  let E := wallEvenSL Γ C o ho
  let F := seamClasses Γ C hi hc hconv hgeo o ho hB
  let hO := interior_subset_cutOpen Γ C hi hc hconv hgeo o ho hB ho
  let hS := seamClasses_simple Γ C hi hc hconv hgeo o ho hB
  let hD := seamClasses_disjoint Γ C hi hc hconv hgeo o ho hB
  let hE := WP.V5.Stage1.CoreCatalogue.even_finite_area Γ C hi hc hconv hgeo o ho hf
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let Q := cutSurface Γ C hi hc hconv hgeo o ho hB hf
  have hQ : Q = quotientSurface Γ C hi hc hconv ⟨o, ho⟩ hgeo hf :=
    cutSurface_eq Γ C hi hc hconv hgeo o ho hB hf
  have hArea : Q.area univ = canonicalArea Γ C univ := by rw [hQ]; rfl
  have hEuler : singularEuler Q.Point = singularEuler (Space Γ C) := by rw [hQ]; rfl
  have hg := finiteCut_gauss_bonnet E hE F hS hD o hO
  change (Q.area univ).toReal = -2 * Real.pi * (singularEuler Q.Point : ℝ) at hg
  rw [hArea, hEuler] at hg
  exact hg

/-- Literal complete-quotient homeomorphism identifies the original
cofinite area with the actual bordered core area. -/
theorem actual_bordered_canonicalArea_eq_cofinite_of_homeomorph
    (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hFinite : OrbitSurface.area Δ univ ≠ ⊤) (e : OrbitSurface Δ ≃ₜ OrbitSurface Γ) :
    (canonicalArea Γ C univ).toReal = (OrbitSurface.area Δ univ).toReal := by
  obtain ⟨H⟩ := exists_actual_core_homotopy_equiv Γ C hi hc hconv hgeo hB o ho
  have hEuler : singularEuler (OrbitSurface Δ) = singularEuler (Space Γ C) :=
    singularEuler_equiv_of_homotopyEquiv (e.toHomotopyEquiv.trans H)
  have hco := RationalActualCoreEuler.toReal_area_euler Δ hFinite
  change (OrbitSurface.area Δ univ).toReal =
    -2 * Real.pi * (singularEuler (OrbitSurface Δ) : ℝ) at hco
  rw [actual_bordered_canonicalArea_eq_singularEuler Γ C hi hc hconv hgeo o ho hB hf,
    hco, hEuler]

end WP.V5.Local.WeilPetersson
