import Papers.WP.Proof.Local.PositiveGenusScreen.Genus
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCompletion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveGenusScreen
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.PositiveCoreGenus WP.V5.Local.CutPairInterior
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.ConformalWitness.ActualCrossing
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion ConvexDomain
open WP.Topology

/-- The true closed-piece conjugacy carries the original once-crossing
loops to ANY other actual cut component with the SAME whole ambient image.
This proves positive genus of the component selected by the original marked
cut catalogue, without comparing weak realizations or assuming genus equality. -/
theorem actual_same_image_cut_positive_genus
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F E : Finset (Classes.Primitive Delta)) (z w : ℍ)
    (hz : z∈cutOpen Delta F) (hw : w∈cutOpen Delta E)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hF : ∀c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hdF : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hE : ∀c∈E,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hdE : ∀c∈E,∀d∈E,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hImage : ambientComponentImage Delta F z=ambientComponentImage Delta E w)
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hu : (((deckEquiv Delta).symm u.deck : Delta):SL(2,ℝ))∈pieceGroup Delta F z)
    (hv : (((deckEquiv Delta).symm v.deck : Delta):SL(2,ℝ))∈pieceGroup Delta F z)
    (hsu : (FreeLoops.primitiveLoop Delta u).Simple)
    (hsv : (FreeLoops.primitiveLoop Delta v).Simple)
    (hCross : SingleCrossing (FreeLoops.primitiveLoop Delta u) (FreeLoops.primitiveLoop Delta v)) :
    0<(OriginalBD.borderedGeometry Delta E w hw hf hE hdE).genus := by
  obtain ⟨gamma,hgamma⟩:=exists_sameImageTransporter Delta F E z w hz hImage
  obtain ⟨huI,hvI,hsa,hsb,hc,hboundary,_⟩:=
    original_crossing_pair_in_same_closed_core Delta F hF hdF z hz u v hu hv hsu hsv hCross
  let a:=originalCoreLoop Delta F z u huI
  let b:=originalCoreLoop Delta F z v hvI
  let e:=closedPieceConjugacy Delta F E z w gamma hgamma
  let ec : C(Space (pieceGroup Delta F z) (pieceDomain Delta F z),
      Space (pieceGroup Delta E w) (pieceDomain Delta E w)):=⟨e,e.continuous⟩
  let a':=SimpleLoopPrimitive.mapLoop ec a
  let b':=SimpleLoopPrimitive.mapLoop ec b
  have hsa' : a'.Simple:=fun _ hs _ ht he=>hsa hs ht (e.injective he)
  have hsb' : b'.Simple:=fun _ hs _ ht he=>hsb hs ht (e.injective he)
  have htrace (f : ClosedLoop (Space (pieceGroup Delta F z) (pieceDomain Delta F z))) :
      (SimpleLoopPrimitive.mapLoop ec f).trace=e '' f.trace:=range_comp e f.map
  have hCross' : SingleCrossing a' b':=by
    obtain ⟨p,hp,hcp⟩:=hc
    have hp':=singleCrossing_image e e.toHomeomorph.isOpenEmbedding a.trace b.trace p hp hcp
    have haTrace : a'.trace=e '' a.trace:=htrace a
    have hbTrace : b'.trace=e '' b.trace:=htrace b
    exact ⟨e p,by simpa only [haTrace,hbTrace] using hp'.1,
      by simpa only [haTrace,hbTrace] using hp'.2⟩
  apply actual_closed_core_positive_genus_of_crossing Delta E w hw hf hE hdE a' b' hsa' hsb' hCross'
  · intro t ht
    exact (hboundary t).1 ((closedPieceConjugacy_boundary Delta F E z w gamma hgamma (a.map t)).mpr ht)
  · intro t ht
    exact (hboundary t).2 ((closedPieceConjugacy_boundary Delta F E z w gamma hgamma (b.map t)).mpr ht)

end WP.V5.Local.PositiveGenusScreen
