import Papers.WP.Proof.Local.CutSimplicity.FullCut
import Papers.WP.Proof.Local.Complement.AxisContainment

/-! The paper-specific complement exclusion starts here. Every word and
filled region is from the literal B-union-B² catalog; classical inputs
above contain no such data or conclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.Complement
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.CoreEnds
open WP.V5.Local.WordClusters WP.V5.Local.FullWordCut WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

def Complementary (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P)) : Prop :=
  ∀ (s : Cluster B hc h W D) (hs : Nonannular B hc h W D s),
    Disjoint (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c)
      (B.surface.project ⁻¹' ((clusterSupport B hc h W D P s hs).piece.point ''
        intrinsicInterior (clusterSupport B hc h W D P s hs).piece.model))

theorem complementary_word_not_nonannular
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (hcomp : Complementary B hc h W D P c) (w : axialWords W)
    (hg : axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h)
      (fullCutAxes B hc h W D P) c) :
    ¬Nonannular B hc h W D (wordCluster B hc h W D w) := by
  intro hn
  let s := wordCluster B hc h W D w
  let Q := clusterSupport B hc h W D P s hn
  have ha : axisSet w.val ⊆ componentClosure (sourceGroup B.surface h)
      (fullCutAxes B hc h W D P) c :=
    stabilizer_axis_in_closure _ _ (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P)
      c (axialWordDeck D w) hg (Finset.mem_filter.mp w.property).2
  have htrace : closedWordTrace B.surface w.val ⊆ Q.piece.point '' intrinsicInterior Q.piece.model := by
    rw [← closedWordClass_trace B.surface hc h B.curves W D w]
    exact Q.contains _ (wordClass_mem_cluster B hc h W D w)
  have hdis : Disjoint (componentClosure (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c)
      (B.surface.project ⁻¹' (Q.piece.point '' intrinsicInterior Q.piece.model)) :=
    (hcomp s hn).closure_left (Q.piece.image_open.preimage (source_projection_continuous B.surface hc))
  have hz : (D w).root.axis 0 ∈ axisSet w.val := by
    rw [(D w).axisSet_eq]
    exact mem_range_self 0
  exact Set.disjoint_left.mp hdis (ha hz) (htrace ⟨_,hz,rfl⟩)

theorem complementary_axial_word_peripheral
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (hcomp : Complementary B hc h W D P c) (w : axialWords W)
    (hg : axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h)
      (fullCutAxes B hc h W D P) c) :
    AmbientPeripheral (componentClosure (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c) w.val := by
  have hn := complementary_word_not_nonannular B hc h W D P c hcomp w hg
  have hann := (cluster_dichotomy B hc h W D (wordCluster B hc h W D w)).resolve_left hn
  obtain ⟨L,hL⟩ := annular_word_is_lifted_wall B hc h W D P w hann
  have hs := WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P
  have ha := stabilizer_axis_in_closure _ _ hs c (axialWordDeck D w) hg (Finset.mem_filter.mp w.property).2
  refine Or.inl ⟨(Finset.mem_filter.mp w.property).2, ?_⟩
  intro z hz
  have hclosed : IsClosed (componentClosure (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c) := isClosed_closure
  rw [hclosed.frontier_eq]
  refine ⟨ha hz, ?_⟩
  intro hi
  have hzR := (Classical.cut_component_geometry _ _ hs c).2 ▸ hi
  have hzcut : z ∈ projection (sourceGroup B.surface h) ⁻¹'
      downstairsCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := by
    rw [preimage_downstairsCut_eq_liftedWalls]
    exact mem_iUnion.mpr ⟨L,hL ▸ hz⟩
  exact hzR.1 hzcut

/-- The nonidentity requirement is explicit; the two products from a
noncommuting pair will satisfy it by the already proved group lemma. -/
theorem complementary_word_peripheral
    (c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P))
    (hcomp : Complementary B hc h W D P c) (g : Deck (sourceGroup B.surface h))
    (hW : (g : PSL2) ∈ W) (hg : g ∈ componentStabilizer (sourceGroup B.surface h)
      (fullCutAxes B hc h W D P) c) (hne : g ≠ 1) :
    AmbientPeripheral (componentClosure (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c) (g : PSL2) := by
  by_cases hax : IsAxial (g : PSL2)
  · let w : axialWords W := ⟨g.val, Finset.mem_filter.mpr ⟨hW,hax⟩⟩
    have he : axialWordDeck D w = g := Subtype.ext rfl
    exact complementary_axial_word_peripheral B hc h W D P c hcomp w (he.symm ▸ hg)
  · exact Or.inr ⟨fun he => hne (Subtype.ext he),hax⟩

end WP.V5.Local.Complement
