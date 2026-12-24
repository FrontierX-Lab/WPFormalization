import Papers.WP.Proof.Local.NativeCoreEmbedding.PointMap
import Papers.WP.Proof.Local.SupportConjugation.CoreGraph

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.NativeCoreEmbedding
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.SupportConjugation WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking

/-- Exact physical trace transport by a map fixed on EVERY actual native
covering point. The commutation premise is independently discharged by the
real coreToAmbient map, not asserted as a tuple/integration identity. -/
theorem trace_image_of_projection_commutes
    (S : QuotientSurface.{u}) (T : QuotientSurface.{v}) (f : S.Point → T.Point)
    (hComm : ∀ z ∈ S.domain, f (S.project z)=T.project z)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (w : PSL2) (hw : w ∈ sourceDeck S) (hax : IsAxial w) :
    f '' closedWordTrace S w=closedWordTrace T w := by
  rw [closedWordTrace,closedWordTrace,Set.image_image]
  apply Set.image_congr
  intro z hz
  apply hComm
  rw [hCore]
  exact CoreCover.axisSet_subset_core (sourceDeck S) w hw hax hz

/-- The ENTIRE intrinsic actual word graph maps to exactly the same ambient
physical word graph. This retains both orientations and all pair products;
parabolics are consistently outside the hyperbolic trace catalogue. -/
theorem wordGraph_image_of_projection_commutes
    (S : QuotientSurface.{u}) (T : QuotientSurface.{v}) (f : S.Point → T.Point)
    (hComm : ∀ z ∈ S.domain, f (S.project z)=T.project z)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) {j : ℕ}
    (a : Fin j → PSL2) (ha : ∀ i, a i ∈ sourceDeck S) :
    f '' wordGraph S a=wordGraph T a := by
  rw [wordGraph,wordGraph,Set.image_iUnion]
  apply iUnion_congr
  intro w
  exact trace_image_of_projection_commutes S T f hComm hCore w.val
    (shortBasedWords_mem_group a _ ha w.val (Finset.mem_filter.mp w.property).1)
    (Finset.mem_filter.mp w.property).2

end WP.V5.Local.NativeCoreEmbedding
