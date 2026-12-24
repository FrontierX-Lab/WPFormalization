import Papers.WP.Proof.Local.CutSimplicity.AnnularPairs

/-! IsSimpleCut is now a proved conclusion for the actual full word cut.
All paper-specific pair classifications are proved here; the only new
ordinary deferral is the generic local boundary-crossing theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CutSimplicity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut WP.V5.Local.SupportCut WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem fullCutClasses_disjoint (γ δ : B.curves.Primitive)
    (hγ : γ ∈ fullCutClasses B hc h W D P) (hδ : δ ∈ fullCutClasses B hc h W D P)
    (hne : γ ≠ δ) : Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  rcases Finset.mem_union.mp hγ with hbγ | haγ
  · rcases Finset.mem_union.mp hδ with hbδ | haδ
    · exact allBoundaryClasses_disjoint B hc h W D P γ δ hbγ hbδ hne
    · exact (annular_boundaryClasses_disjoint B hc h W D P δ γ haδ hbγ hne.symm).symm
  · rcases Finset.mem_union.mp hδ with hbδ | haδ
    · exact annular_boundaryClasses_disjoint B hc h W D P γ δ haγ hbδ hne
    · exact annularClasses_disjoint B hc h W D γ δ haγ haδ hne

include hc in
theorem simple_sourceAxis (γ : B.curves.Primitive) (hs : SimpleTrace B γ) :
    Set.InjOn (fun t : ℝ => projection (sourceGroup B.surface h)
      ((sourceCurveAxis B.surface B.curves h γ).axis t))
        (Ico 0 (sourceCurveAxis B.surface B.curves h γ).period) := by
  intro s hs' t ht' he
  apply hs hs' ht'
  apply (sourceRead B.surface hc h).injective
  change sourceRead B.surface hc h (B.surface.project ((B.curves.representative γ).axis s)) =
    sourceRead B.surface hc h (B.surface.project ((B.curves.representative γ).axis t))
  rw [sourceRead_project, sourceRead_project]
  exact he

/-- No own geometric cut-simplicity premise remains in this statement. -/
theorem fullCut_isSimple :
    IsSimpleCut (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := by
  constructor
  · intro i
    exact simple_sourceAxis B hc h _ (fullCutClass_simple B hc h W D P i)
  · intro i j hij
    change Disjoint (pslAxisTrace (sourceGroup B.surface h)
      (sourceCurveAxis B.surface B.curves h (fullCutClass B hc h W D P i)))
      (pslAxisTrace (sourceGroup B.surface h)
        (sourceCurveAxis B.surface B.curves h (fullCutClass B hc h W D P j)))
    rw [← sourceRead_trace B.surface hc h B.curves, ← sourceRead_trace B.surface hc h B.curves]
    apply (Set.disjoint_image_iff (sourceRead B.surface hc h).injective).2
    exact fullCutClasses_disjoint B hc h W D P _ _
      (fullCutClass_mem B hc h W D P i) (fullCutClass_mem B hc h W D P j)
      (fun he => hij (fullCutClass_injective B hc h W D P he))

end WP.V5.Local.CutSimplicity
