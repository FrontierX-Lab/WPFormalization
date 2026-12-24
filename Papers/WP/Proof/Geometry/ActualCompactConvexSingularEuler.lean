import Papers.WP.Proof.Geometry.ActualCompactConvexAbsoluteCW
import Papers.WP.Proof.Topology.FiniteTwoDimensionalCWSingularEuler

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)
variable (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
variable (ho : o ∈ interior C) (hQ : IsCompact (imageDomain Γ C))

include hInv hc hconv ho hQ in
/-- The same actual Q and the same absolute CW have finite rational homology in every
degree, vanish above dimension two, and have their TRUE singular Betti Euler count.
H2 is retained; the Euler expression is not defined by the constructed cells. -/
theorem exists_actual_compact_convex_singular_euler_at_center
    (hgeo : LocallyGeodesicBoundary C) :
    ∃ (G : Finset Γ) (P : Finset SL(2, ℝ)) (f : (G ⊕ P) → ℂ →ᴬ[ℝ] ℝ),
      ∃ (hcompact : IsCompact (affineRegion f))
        (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f),
        1 ∉ G ∧ fundamentalDomain Γ C o = C ∩ finiteDirichletRegion Γ o G ∧
        (∀ i, f i (klein o) < 0) ∧
        ∃ χ : (Fin 2 → ℝ) → Space Γ C,
          ContinuousOn χ (closedBall 0 1) ∧
          BijOn χ (ball 0 1) (fundamentalSkeleton Γ C o)ᶜ ∧
          MapsTo χ (sphere 0 1) (fundamentalSkeleton Γ C o) ∧
          χ '' closedBall 0 1 = univ ∧
          ∃ c : CWComplex (univ : Set (Space Γ C)),
            @RelCWComplex.Finite (Space Γ C) _ univ ∅
              (@CWComplex.instRelCWComplex _ _ univ c) ∧
            Nat.card (c.cell 0) = (actualVertexValues Γ C o f).card ∧
            Nat.card (c.cell 1) = (projectedFaceSets Γ C o f).card ∧
            Nat.card (c.cell 2) = 1 ∧
            (∀ n : ℕ, 3 ≤ n → IsEmpty (c.cell n)) ∧
            (∀ n, Module.Finite ℚ (WP.Topology.RationalHomology.group (Space Γ C) n)) ∧
            (∀ n, CategoryTheory.Limits.IsZero
              (WP.Topology.RationalHomology.group (Space Γ C) (n + 3))) ∧
            WP.Topology.RationalRelativeDisk.bettiEuler (Space Γ C) =
              ((actualVertexValues Γ C o f).card : ℤ) - (projectedFaceSets Γ C o f).card + 1 ∧
            ∃ (v : ActualVertex Γ C o f ≃ c.cell 0)
              (e : ProjectedFace Γ C o f ≃ c.cell 1) (k : c.cell 2),
              (∀ a, c.map 0 (v a) ![] = a.val) ∧
              (∀ a (t : I), c.map 1 (e a) ![2 * (t : ℝ) - 1] =
                actualNativeArc Γ C o f hcompact hmodel a t) ∧
              ∀ x, c.map 2 k x = χ x := by
  obtain ⟨G, P, f, hcompact, hmodel, hG, hcut, hstrict, χ, hχ, hb, hs, hcover,
    c, hfinite, hcard0, hcard1, hcard2, hdim, v, e, k, hv, he, hk⟩ :=
    exists_actual_compact_convex_absolute_CW_at_center Γ C o hInv hc hconv ho hQ hgeo
  let : CWComplex (univ : Set (Space Γ C)) := c
  let : RelCWComplex.Finite (univ : Set (Space Γ C)) := hfinite
  obtain ⟨hF, hZ, hE⟩ := RationalClassicalCW.finite_two_dimensional_singular_euler (Space Γ C) hdim
  refine ⟨G, P, f, hcompact, hmodel, hG, hcut, hstrict, χ, hχ, hb, hs, hcover,
    c, hfinite, hcard0, hcard1, hcard2, hdim, hF, hZ, ?_, v, e, k, hv, he, hk⟩
  change RationalRelativeDisk.bettiEuler (Space Γ C) =
    (Nat.card (c.cell 0) : ℤ) - Nat.card (c.cell 1) + Nat.card (c.cell 2) at hE
  simpa only [hcard0, hcard1, hcard2, Nat.cast_one] using hE

include hInv hc hconv ho hQ in
/-- CONDITIONAL consumer for an already given B whose original surface is literally this
actual quotientSurface. It constructs the original seven-field F with identity homotopy;
it does not construct B and is not a premise of the actual Q CW or singular Euler producer. -/
theorem exists_finiteSurfaceCWModel_of_surface_eq
    (hgeo : LocallyGeodesicBoundary C)
    (B : WP.External.HyperbolicPacking.BorderedGeometry.{0, 0})
    (hB : B.surface = quotientSurface Γ C hInv hc hconv ⟨o, ho⟩ hgeo
      (area_finite_of_compact_image Γ C hQ)) :
    ∃ F : WP.External.ShortSurfaceEulerGeometry.FiniteSurfaceCWModel B,
      F.Carrier = B.surface.Point ∧
      HEq F.equivalent (ContinuousMap.HomotopyEquiv.refl B.surface.Point) := by
  obtain ⟨G, P, f, hcompact, hmodel, hG, hcut, hstrict, χ, hχ, hb, hs, hcover,
    c, hfinite, hcard0, hcard1, hcard2, hdim, _⟩ :=
    exists_actual_compact_convex_absolute_CW_at_center Γ C o hInv hc hconv ho hQ hgeo
  have mkModel (S : WP.External.HyperbolicPacking.QuotientSurface.{0})
      (c : CWComplex (univ : Set S.Point))
      (hf : @RelCWComplex.Finite S.Point _ univ ∅ (@CWComplex.instRelCWComplex _ _ univ c))
      (hd : ∀ n : ℕ, 3 ≤ n → IsEmpty (c.cell n))
      (D : WP.External.HyperbolicPacking.BorderedGeometry.{0, 0}) (hD : D.surface = S) :
      ∃ F : WP.External.ShortSurfaceEulerGeometry.FiniteSurfaceCWModel D,
        F.Carrier = D.surface.Point ∧
        HEq F.equivalent (ContinuousMap.HomotopyEquiv.refl D.surface.Point) := by
    subst S
    let : CWComplex (univ : Set D.surface.Point) := c
    let : RelCWComplex.Finite (univ : Set D.surface.Point) := hf
    exact ⟨{
      Carrier := D.surface.Point
      topology := inferInstance
      hausdorff := inferInstance
      cw := c
      finiteType := inferInstance
      dimension_two := hd
      equivalent := ContinuousMap.HomotopyEquiv.refl D.surface.Point }, rfl, HEq.rfl⟩
  exact mkModel (quotientSurface Γ C hInv hc hconv ⟨o, ho⟩ hgeo
    (area_finite_of_compact_image Γ C hQ)) c hfinite hdim B hB

end WP.Geometry.HyperbolicModel.ConvexDomain
