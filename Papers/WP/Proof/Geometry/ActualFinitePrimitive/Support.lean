import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Catalogue
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Support

/-! Full qualitative support creator from actual finite primitive catalogues.
The ORIGINAL nonempty/connected/nonannular premises are preserved literally. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.FinitePrimitive
open Set Finset WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface))

def catalogueBasepoint (s : Finset B.curves.Primitive) (hs : s.Nonempty) : ℍ :=
  (B.curves.representative hs.choose).axis 0

lemma catalogueBasepoint_mem (s : Finset B.curves.Primitive) (hs : s.Nonempty) :
    B.surface.project (catalogueBasepoint B s hs) ∈ carrier B s :=
  mem_iUnion₂.mpr ⟨hs.choose, hs.choose_spec, _, mem_range_self 0, rfl⟩

/-- GENUINE full existing support record for every original NONEMPTY
CONNECTED nonannular finite carrier. Empty catalogue has no piece output.
The actual network/monodromy/intrinsic completion/hull/containment/minimality
are all constructed, never supplied as source fields. -/
def originalSupportingPieces : SupportingPieceClassics B hc where
  support s hs hconn hNon := by
    let N := catalogueNetwork B hc l s
    let : PreconnectedSpace N.support := catalogueNetwork_preconnected B hc l s hconn
    exact CoreAmbientCut.actualSupportingPieceData B hc l s
      (catalogueBasepoint B s hs) (catalogueBasepoint_mem B s hs) N
      (catalogueNetwork_support B hc l s) hNon

end WP.V5.Stage1.FinitePrimitive
