import Papers.WP.Proof.Local.CutSimplicity.FullCut

/-! The original noncyclic actual based B∪B² subgroup has a unique common
component of the actual full cut. No generator/product ellipticity, cut
simplicity, arbitrary carrier label or simultaneous conjugator is assumed.
The choice between a filled and complementary component remains open. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CutSimplicity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.FullWordCut WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) {j : ℕ} (a : Fin j → PSL2)
  (hΓ : ∀ i, a i ∈ (sourceGroup B.surface h).val.group)
  (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
  (P : SupportingPieceClassics B hc)
include hΓ

theorem noncyclic_based_tuple_unique_component (hn : ¬IsCyclic (tupleGeneratedGroup a)) :
    ∃! c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h (shortBasedWords a) D P),
      tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
        (fullCutAxes B hc h (shortBasedWords a) D P) c).map (sourceGroup B.surface h).val.group.subtype := by
  exact FullWordCut.noncyclic_based_tuple_unique_component B hc h a hΓ D P
    (fullCut_isSimple B hc h (shortBasedWords a) D P) hn

end WP.V5.Local.CutSimplicity
