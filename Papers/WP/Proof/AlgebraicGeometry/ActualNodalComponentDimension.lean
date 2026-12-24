import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentSmoothPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveDimension

/-! Krull dimension of the actual original reduced closed components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves


private theorem closedComponent_exists_genericPoint {X A : Scheme.{0}} (i : A ⟶ X)
    [IsClosedImmersion i] (hI : Set.range i ∈ irreducibleComponents X) :
    ∃ v : A, IsGenericPoint v Set.univ := by
  let u := hI.1.genericPoint
  have hu : IsGenericPoint u (Set.range i) :=
    hI.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hI)
  obtain ⟨v, hv⟩ := hu.mem
  refine ⟨v, isGenericPoint_iff_specializes.mpr fun w => ⟨fun _ => Set.mem_univ w, fun _ => ?_⟩⟩
  exact i.isClosedEmbedding.isInducing.specializes_iff.mp
    (hv.symm ▸ hu.specializes (Set.mem_range_self w))

/-- The reduced scheme on an actual irreducible closed component is integral. -/
theorem actualReducedClosedComponent_isIntegral {X A : Scheme.{0}} [IsReduced A]
    (i : A ⟶ X) [IsClosedImmersion i] (hI : Set.range i ∈ irreducibleComponents X) :
    IsIntegral A := by
  obtain ⟨v, hv⟩ := closedComponent_exists_genericPoint i hI
  let : IrreducibleSpace A := (irreducibleSpace_def A).mpr hv.isIrreducible
  exact isIntegral_of_irreducibleSpace_of_isReduced A

/-- The original reduced closed component has Krull dimension one. -/
theorem actualNodal_closedComponent_dimension_eq_one
    {K : Type} [Field K] [IsAlgClosed K] {X A : Scheme.{0}} [IsNoetherian X]
    [IsReduced X] [IsReduced A] (q : X ⟶ Spec (CommRingCat.of K))
    (hNodal : AtWorstNodal q) (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    topologicalKrullDim A = 1 := by
  apply le_antisymm
  · exact i.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans
      (WP.AlgebraicGeometry.actualNodalCurve_dimensionLeOne q hNodal)
  obtain ⟨U, hU, a, t, ha, ht, hKer⟩ :=
    actualNodal_closedComponent_exists_principalRationalPoint q hNodal i hI
  have hBasic : Set.Nonempty (A.basicOpen t : Set A) :=
    (Opens.ne_bot_iff_nonempty _).mp (ht ∘ (AlgebraicGeometry.basicOpen_eq_bot_iff t).mp)
  obtain ⟨y, hy⟩ := hBasic
  have hy' : y ∉ Set.range (a ≫ U.ι) := by
    rw [actualPrincipalRationalPoint_basicOpen_eq_compl_range (i ≫ q) hU a ha t hKer] at hy
    exact hy.2
  let z := (a ≫ U.ι) (IsLocalRing.closedPoint K)
  obtain ⟨v, hv⟩ := closedComponent_exists_genericPoint i hI
  have hGen (w : A) : v ⤳ w := hv.specializes (Set.mem_univ w)
  let : PartialOrder ↥A := specializationOrder ↥A
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := A)),
    Order.one_le_krullDim_iff]
  by_cases he : z = v
  · refine ⟨y, v, lt_of_le_of_ne (hGen y) ?_⟩
    intro hyv
    exact hy' ⟨IsLocalRing.closedPoint K, he.trans hyv.symm⟩
  · exact ⟨z, v, lt_of_le_of_ne (hGen z) he⟩

end WP.AlgebraicGeometry.MarkedCurves
