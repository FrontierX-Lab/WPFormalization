import Papers.WP.Proof.Local.FullWordCut.FullIndex

/-! The actual catalog class gives a literal deck translate of the actual
word axis. This uses the catalog's conjugacy law, preserving based position;
no common translate is inferred from separate trace equalities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.FullWordCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W)

theorem wordRoot_source_conjugacy (w : axialWords W) :
    pslConjugateOrInverse
      (sourceCurveAxis B.surface B.curves h (closedWordClass B.surface hc h B.curves W D w)).deck
      (D w).root.deck := by
  apply (conjugacy_transport B.surface h _ _).2
  change conjugateOrInverse
    (sourceDeckEquiv B.surface ((sourceDeckEquiv B.surface).symm
      (B.curves.representative (closedWordClass B.surface hc h B.curves W D w)).deck))
    (sourceDeckEquiv B.surface (D w).root.deck)
  rw [MulEquiv.apply_symm_apply]
  exact (B.curves.class_eq_iff _ (axisToSource B.surface hc h (D w).root)).1
    (B.curves.class_representative _)

theorem axisSet_pslAxis {Gamma : SurfaceGroup} (a : PSLAxis Gamma) :
    axisSet (a.deck : PSL2) = range a.axis :=
  axisSet_eq_range _ a.axis a.isometry a.period a.period_pos a.translates

theorem word_axis_source_translate (w : axialWords W) :
    ∃ g : Deck (sourceGroup B.surface h), axisSet w.val =
      (fun z : ℍ => (g : PSL2) • z) '' range
        (sourceCurveAxis B.surface B.curves h (closedWordClass B.surface hc h B.curves W D w)).axis := by
  obtain ⟨g, hg⟩ := conjugateOrInverse_axisSet (sourceGroup B.surface h) _ _
    (wordRoot_source_conjugacy B hc h W D w)
  rw [axisSet_pslAxis, axisSet_pslAxis] at hg
  exact ⟨g, (D w).axisSet_eq.trans hg⟩

/-- For an actual annular word the full cut contains ITS real axis as a
literal lifted wall. The individual transporter is explicit; no claim about
one simultaneous transporter for several words is made. -/
theorem annular_word_is_lifted_wall (P : SupportingPieceClassics B hc)
    (w : axialWords W) (hw : Annular B hc h W D (wordCluster B hc h W D w)) :
    ∃ L : LiftedWall (sourceGroup B.surface h) (fullCutAxes B hc h W D P), axisSet w.val = L.val := by
  have hm : closedWordClass B.surface hc h B.curves W D w ∈ fullCutClasses B hc h W D P :=
    Finset.mem_union_right _ (annular_word_mem B hc h W D w hw)
  obtain ⟨g, hg⟩ := word_axis_source_translate B hc h W D w
  refine ⟨⟨axisSet w.val, fullCutIndex B hc h W D P _ hm, g, ?_⟩, rfl⟩
  rw [fullCutAxes_index]
  exact hg

end WP.V5.Local.FullWordCut
