import Papers.WP.Proof.Geometry.ActualCompactConvexBoundaryOneSkeleton
import Papers.WP.Proof.Geometry.SingleTwoCellFiniteCW

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Topology.SingleTwoCell

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)
variable (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
variable (ho : o ∈ interior C) (hQ : IsCompact (imageDomain Γ C))

include hInv hc hconv ho hQ in
/-- A fixed true face configuration and ONE same-o disk map give an absolute CW on Q.
Every old native map is retained, and the new 2-map is this same actual characteristic map. -/
theorem exists_actualCompactConvexAbsoluteCW_at_model {ι : Type*} [Fintype ι]
    (f : ι → ℂ →ᴬ[ℝ] ℝ) (hcompact : IsCompact (affineRegion f))
    (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f) :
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
        ∃ (v : ActualVertex Γ C o f ≃ c.cell 0)
          (e : ProjectedFace Γ C o f ≃ c.cell 1) (k : c.cell 2),
          (∀ a, c.map 0 (v a) ![] = a.val) ∧
          (∀ a (t : I), c.map 1 (e a) ![2 * (t : ℝ) - 1] =
            actualNativeArc Γ C o f hcompact hmodel a t) ∧
          ∀ x, c.map 2 k x = χ x := by
  obtain ⟨χ, hχ, hb, hs, hcover⟩ :=
    exists_fundamental_characteristic Γ C o hInv hc hconv ho hQ
  let b := actualCompactConvexBoundaryCW Γ C o f hcompact hmodel hInv hc
  have hfB := actualCompactConvexBoundaryCW_finite Γ C o f hcompact hmodel hInv hc
  have hfinite (n : ℕ) : Finite (b.cell n) := by
    let : CWComplex (fundamentalSkeleton Γ C o) := b
    let : RelCWComplex.Finite (fundamentalSkeleton Γ C o) := hfB
    exact RelCWComplex.FiniteType.finite_cell n
  have hdim (n : ℕ) (hn : 2 ≤ n) : IsEmpty (b.cell n) :=
    actualCompactConvexBoundaryCW_no_higher Γ C o f hcompact hmodel hInv hc n hn
  let c := extendOneTwoCell (fundamentalSkeleton Γ C o) b hfinite hdim χ hχ hb hs hcover
  have hcard := actualCompactConvexBoundaryCW_card Γ C o f hcompact hmodel hInv hc
  refine ⟨χ, hχ, hb, hs, hcover, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extendOneTwoCell_finite _ _ _ _ _ _ _ _ _
  · calc
      Nat.card (c.cell 0) = Nat.card (b.cell 0) := by
        simpa using extendOneTwoCell_card _ b hfinite hdim χ hχ hb hs hcover 0
      _ = _ := hcard.1
  · calc
      Nat.card (c.cell 1) = Nat.card (b.cell 1) := by
        simpa using extendOneTwoCell_card _ b hfinite hdim χ hχ hb hs hcover 1
      _ = _ := hcard.2
  · have : IsEmpty (b.cell 2) := hdim 2 le_rfl
    simpa using extendOneTwoCell_card _ b hfinite hdim χ hχ hb hs hcover 2
  · exact extendOneTwoCell_no_higher _ _ _ _ _ _ _ _ _
  · refine ⟨extendOneTwoCell_lowEquiv _ b hfinite hdim χ hχ hb hs hcover 0 (by decide),
      extendOneTwoCell_lowEquiv _ b hfinite hdim χ hχ hb hs hcover 1 (by decide),
      Sum.inr ⟨⟨rfl⟩⟩, ?_, ?_, ?_⟩
    · exact actualCompactConvexBoundaryCW_vertex Γ C o f hcompact hmodel hInv hc
    · exact actualCompactConvexBoundaryCW_native Γ C o f hcompact hmodel hInv hc
    · intro x
      rfl

include hInv hc hconv ho hQ in
/-- Normal original compact-domain data construct ONE face configuration and ONE same-o
characteristic map. No finite faces, fibers, CW, or matching properties are inputs. -/
theorem exists_actual_compact_convex_absolute_CW_at_center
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
            ∃ (v : ActualVertex Γ C o f ≃ c.cell 0)
              (e : ProjectedFace Γ C o f ≃ c.cell 1) (k : c.cell 2),
              (∀ a, c.map 0 (v a) ![] = a.val) ∧
              (∀ a (t : I), c.map 1 (e a) ![2 * (t : ℝ) - 1] =
                actualNativeArc Γ C o f hcompact hmodel a t) ∧
              ∀ x, c.map 2 k x = χ x := by
  obtain ⟨G, P, f, hcompact, hmodel, hG, hcut, hstrict, b, hb, _⟩ :=
    exists_actual_compact_convex_boundary_CW_at_center Γ C o hInv hc hconv ho hgeo hQ
  subst b
  exact ⟨G, P, f, hcompact, hmodel, hG, hcut, hstrict,
    exists_actualCompactConvexAbsoluteCW_at_model Γ C o hInv hc hconv ho hQ f hcompact hmodel⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
