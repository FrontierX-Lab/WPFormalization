import Papers.WP.Proof.Local.NativeWordHull.ProjectedSupport
import Papers.WP.Proof.Local.AnnularHull.Original

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SelectedSupport
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Literal finite catalogue-index union is the physical word graph. Root
choices merely enumerate genuine closed classes; repeated words are removed
by the original actual class Finset, with no change to physical support. -/
lemma catalogCurve_graph (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (W : Finset PSL2) (E : WordRootFamily (sourceGroup B.surface h) W) :
    (⋃ i, B.curves.trace (catalogCurve B hc h W E i))=⋃ w : axialWords W, closedWordTrace B.surface w.val := by
  rw [←closedWordCatalog_trace B.surface hc h B.curves W E]
  ext p
  constructor
  · intro hp
    obtain ⟨i,hpi⟩ := mem_iUnion.mp hp
    exact mem_iUnion₂.mpr ⟨_,((catalog B hc h W E).equivFin.symm i).property,hpi⟩
  · intro hp
    obtain ⟨gamma,hg,hpg⟩ := mem_iUnion₂.mp hp
    refine mem_iUnion.mpr ⟨(catalog B hc h W E).equivFin ⟨gamma,hg⟩,?_⟩
    simpa only [catalogCurve,Equiv.symm_apply_apply] using hpg

end WP.V5.Local.SelectedSupport
