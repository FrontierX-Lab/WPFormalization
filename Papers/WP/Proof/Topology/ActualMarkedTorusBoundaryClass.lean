import Papers.WP.Proof.Topology.ActualMarkedCoreOrientedDeck

/-! The actual marked boundary of an original compact torus component has
trivial integral class in the actual based matrix group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set FundamentalGroup
open scoped UpperHalfPlane MatrixGroups
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

open PrimitiveAxisBridge WP.Topology WP.Topology.CanonicalOrientableBoundary
open WP.V5.Local.RankTwo

/-- The unique marked boundary of an actual one-ended torus is trivial in
the abelianization of its original matrix group, including its actual sign. -/
theorem actual_marked_torus_boundary_abelianization_one
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint
      (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (U : StandardOrientable.PairModel (finiteCutCompactCore Δ F z hz)
      (markedCoreBoundary Δ F hs hd z hz hf) 1 1)
    (hMark : H1Marking (pieceGroup Δ F z)) (i : markedIndex Δ F z) :
    Abelianization.of (markedEndDeck Δ F hs hd z hz i) = 1 := by
  let valid : 1 ≤ 1 ∨ 1 ≤ 1 := Or.inl le_rfl
  obtain ⟨L,e,p,ε,h⟩ := actual_marked_core_oriented_deck Δ F hs hd z hz hf
    U valid canonicalTorusBase
  let m := e.abelianizationCongr.trans hMark
  obtain ⟨e',he'⟩ := canonical_torus_integral_boundary m (p 0)
  let c := routedLoopClass (p 0) (canonicalBoundaryLoop 1 1 valid 0)
  have hOne : Abelianization.of c = 1 := by
    apply e'.injective
    apply Multiplicative.toAdd.injective
    simpa only [map_one,toAdd_one] using he'
  have he : L 0 = i := by
    obtain ⟨j,hj⟩ := L.surjective i
    exact (congrArg L (Subsingleton.elim 0 j)).trans hj
  have hw := congrArg e.abelianizationCongr hOne
  rw [map_one,abelianizationCongr_of,(h 0).2,he,map_zpow] at hw
  rcases Int.isUnit_iff.mp (h 0).1 with hε | hε
  · simpa only [hε,zpow_one] using hw
  · have hInv := congrArg Inv.inv hw
    simpa only [hε,zpow_neg_one,inv_inv,inv_one] using hInv

end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
