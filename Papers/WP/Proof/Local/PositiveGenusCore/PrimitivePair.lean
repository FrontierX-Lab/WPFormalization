import Papers.WP.Proof.Local.PositiveGenusCore.Genus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveCoreGenus
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.CutPairInterior

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]

/-- SAME original simple once-crossing primitive generators INCLUDED in the
actual whole cut stabilizer force its actual geometric genus positive. No
axis containment, native genus or equality of generated subgroup is supplied. -/
theorem actual_primitive_crossing_forces_positive_cut_genus
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : (((deckEquiv Delta).symm u.deck : Delta) : SL(2,ℝ))∈pieceGroup Delta F z)
    (hv : (((deckEquiv Delta).symm v.deck : Delta) : SL(2,ℝ))∈pieceGroup Delta F z)
    (hsu : (FreeLoops.primitiveLoop Delta u).Simple)
    (hsv : (FreeLoops.primitiveLoop Delta v).Simple)
    (hcross : SingleCrossing (FreeLoops.primitiveLoop Delta u) (FreeLoops.primitiveLoop Delta v)) :
    0<(OriginalBD.borderedGeometry Delta F z hz hf hs hd).genus := by
  obtain ⟨huI,hvI,hsu',hsv',hc',hb',_⟩:=
    original_crossing_pair_in_same_closed_core Delta F hs hd z hz u v hu hv hsu hsv hcross
  exact actual_closed_core_positive_genus_of_crossing Delta F z hz hf hs hd
    (originalCoreLoop Delta F z u huI) (originalCoreLoop Delta F z v hvI)
    hsu' hsv' hc' (fun t=>(hb' t).1) (fun t=>(hb' t).2)

end WP.V5.Local.PositiveCoreGenus
