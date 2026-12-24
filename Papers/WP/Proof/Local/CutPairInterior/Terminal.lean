import Papers.WP.Proof.Local.CutPairInterior.Trace

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CutPairInterior
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]

/-- TWO original simple once-crossing primitive generators contained in the
actual cut stabilizer give the SAME once-crossing pair in the ACTUAL closed
core, avoiding its ENTIRE physical boundary, with BOTH literal periods. All
axis containment, class distinction and physical-boundary exclusions are
proved internally. The generated subgroup is only included in this stabilizer. -/
theorem original_crossing_pair_in_same_closed_core
    (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z∈cutOpen Delta F)
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : (((deckEquiv Delta).symm u.deck : Delta) : SL(2,ℝ))∈pieceGroup Delta F z)
    (hv : (((deckEquiv Delta).symm v.deck : Delta) : SL(2,ℝ))∈pieceGroup Delta F z)
    (hsu : (FreeLoops.primitiveLoop Delta u).Simple)
    (hsv : (FreeLoops.primitiveLoop Delta v).Simple)
    (hcross : SingleCrossing (FreeLoops.primitiveLoop Delta u) (FreeLoops.primitiveLoop Delta v)) :
    ∃ (huI : range u.axis⊆cutComponent Delta F z)
      (hvI : range v.axis⊆cutComponent Delta F z),
      (originalCoreLoop Delta F z u huI).Simple ∧
      (originalCoreLoop Delta F z v hvI).Simple ∧
      SingleCrossing (originalCoreLoop Delta F z u huI) (originalCoreLoop Delta F z v hvI) ∧
      (∀t : unitInterval,
        (originalCoreLoop Delta F z u huI).map t∉boundary (pieceGroup Delta F z) (pieceDomain Delta F z) ∧
        (originalCoreLoop Delta F z v hvI).map t∉boundary (pieceGroup Delta F z) (pieceDomain Delta F z)) ∧
      (originalInteriorAxis Delta F z u huI).period=u.period ∧
      (originalInteriorAxis Delta F z v hvI).period=v.period := by
  obtain ⟨huI,hvI⟩:=intersecting_distinct_axes_in_component_of_deck_mem Delta F hs hd z hz u v hu hv
    (original_singleCrossing_classes_distinct Delta u v hsu hcross)
    (original_singleCrossing_class_traces_meet Delta u v hcross)
  exact ⟨huI,hvI,originalCoreLoop_simple Delta F z u huI hsu,
    originalCoreLoop_simple Delta F z v hvI hsv,
    originalCoreLoop_singleCrossing Delta F z u v huI hvI hcross,
    fun t=>⟨originalCoreLoop_avoids_boundary Delta F z hz u huI t,
      originalCoreLoop_avoids_boundary Delta F z hz v hvI t⟩,
    rfl,rfl⟩

end WP.V5.Local.CutPairInterior
