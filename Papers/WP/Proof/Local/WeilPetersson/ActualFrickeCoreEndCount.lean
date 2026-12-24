import Papers.WP.Proof.Topology.ClosedCylinderEndCount
import Papers.WP.Proof.Local.MarkedReference.ActualTargetClosedEnds
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories

/-! Identify the exact number of cusp and physical boundary ends of an
original Fuchsian core through its actual complete quotient. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels
open WP.Topology WP.V5.Local.MarkedReference WP.V5.Stage1.CoreDoubleSeam

namespace WP.V5.Local.WeilPetersson

private def nativeOrbitHomeomorphOfEq {Γ G : Subgroup SL(2, ℝ)} (he : Γ = G) :
    OrbitSurface Γ ≃ₜ OrbitSurface G := by
  cases he
  exact Homeomorph.refl _

set_option maxHeartbeats 2600000 in
-- The original compact cut and complete even double retain dependent native group instances.
/-- End count from the actual complete quotients with their original
compact cores and their literal closed end cylinders. -/
theorem actual_bordered_end_count_eq_cofinite_of_homeomorph
    (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hFinite : OrbitSurface.area Δ univ ≠ ⊤) (e : OrbitSurface Δ ≃ₜ OrbitSurface Γ) :
    Nat.card (ParabolicCuspClass Δ) =
      Nat.card (ConnectedComponents (boundary Γ C)) + Nat.card (ParabolicCuspClass Γ) := by
  let E := wallEvenSL Γ C o ho
  let F := seamClasses Γ C hi hc hconv hgeo o ho hB
  let hO := interior_subset_cutOpen Γ C hi hc hconv hgeo o ho hB ho
  let hS := seamClasses_simple Γ C hi hc hconv hgeo o ho hB
  let hD := seamClasses_disjoint Γ C hi hc hconv hgeo o ho hB
  let hE := WP.V5.Stage1.CoreCatalogue.even_finite_area Γ C hi hc hconv hgeo o ho hf
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let D := pieceGroup E F o
  let C' := pieceDomain E F o
  have heD : D = Γ := pieceGroup_eq Γ C hi hc hconv hgeo o ho hB
  have heC : C' = C := pieceDomain_eq Γ C hi hc hconv hgeo o ho hB
  let d : ℝ := 1/8
  have hd : 0 < d := by norm_num [d]
  have hd' : d < 1 / 4 := by norm_num [d]
  let ref := actualClosedCuspCylinders Δ d hd hd'
  let target := actualTargetClosedCylinderEnds E F hS hD o hO
  let : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hFinite
  let : Finite (ConnectedComponents (boundary D C')) := finite_cut_boundary_components E F hS hD o hO
  let : Finite (ParabolicCuspClass D) := finite_finiteCutCuspClasses E F o hO hE
  let : Finite (markedIndex E F o) :=
    inferInstanceAs (Finite (ConnectedComponents (boundary D C') ⊕ ParabolicCuspClass D))
  let : ∀ i : ParabolicCuspClass Δ, CompactSpace (AddCircle (cuspClassShift Δ i)) :=
    fun i => compactSpace_addCircle_of_ne_zero _ (cuspClassShift_ne_zero Δ i)
  let : ∀ i : markedIndex E F o, CompactSpace (actualTargetEndCircle E F hS hD o hO i) := by
    intro i
    cases i with
    | inr c =>
      change CompactSpace (AddCircle (cuspClassShift D c))
      exact compactSpace_addCircle_of_ne_zero _ (cuspClassShift_ne_zero D c)
    | inl j =>
      let ax := markedBoundaryPrimitiveAxis E F hS hD o hO j
      let γ := (deckEquiv D).symm ax.deck
      have hγ := representedAxis_hyperbolic D ax γ ((deckEquiv D).apply_symm_apply ax.deck).symm
      change CompactSpace (AddCircle (translationLength (γ : SL(2, ℝ))))
      exact compactSpace_addCircle_of_ne_zero _ (translationLength_pos γ hγ).ne'
  let : ∀ i : markedIndex E F o, ConnectedSpace (actualTargetEndCircle E F hS hD o hO i) :=
    fun i => by cases i <;> exact inferInstanceAs (ConnectedSpace (AddCircle _))
  have hRef : IsCompact (deepParabolicTruncation Δ d) :=
    isCompact_deepParabolicTruncation Δ hFinite d hd
  have hTarget : IsCompact (actualTargetCompactSet E F o hO) := by
    let : CompactSpace (finiteCutCompactCore E F o hO) :=
      isCompact_iff_compactSpace.mp (finiteCutCompactCore_compact E F o hO hE hS hD)
    let H := actualTargetCompactHomeomorph E F o hO
    exact isCompact_iff_compactSpace.mpr (H.surjective.compactSpace H.continuous)
  have hCount := closedCylinderEnds_card_eq_of_homeomorph ref target hRef hTarget
    (e.trans (nativeOrbitHomeomorphOfEq heD.symm))
  have hSum : Nat.card (markedIndex E F o) =
      Nat.card (ConnectedComponents (boundary D C')) + Nat.card (ParabolicCuspClass D) := Nat.card_sum
  have h := hCount.trans hSum
  rw [heD, heC] at h
  exact h

end WP.V5.Local.WeilPetersson
