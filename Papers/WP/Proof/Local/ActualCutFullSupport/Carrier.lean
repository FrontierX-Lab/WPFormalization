import Papers.WP.Proof.Local.ActualCutFullSupport.Components
import Papers.WP.Proof.Local.SelectedSupport.Forward

/-! The missing reverse geometric implication for EVERY genuine finite
cut: a full native tuple produces an ORIGINAL ambient nonannular carrier
with exactly that same physical component. No alternate-root assignment
or requested support-equality field is supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutFullSupport
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Local.SelectedSupport
open WP.V5.Local.SupportConjugation WP.V5.Local.TupleAnnular WP.V5.Local.BasedCarrier
open WP.V5.Local.FilledComponent WP.V5.Local.CosetUnfolding
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance carrierLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance carrierLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group F)
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "S"=>FiniteCut.finiteCutQuotientSurface l.group HF F hs hd z hz
variable (SP:SupportingPieceClassics B hc)
include h hs hd hz

theorem full_selects_original_cluster {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S))
    (E:WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (hFull:wordHullFillsDomain (S) a) :
    ∃t:SupportCluster B hc h (shortBasedWords a) E,
      filledInterior B hc h (shortBasedWords a) E SP t=actualImage B l F z:=by
  obtain ⟨p,hp,hImage⟩:=full_ambient_hull_image B hc h l F hs hd z hz a ha hFull
  have hUnion:(⋃i,B.curves.trace (catalogCurve B hc h (shortBasedWords a) E i))=wordGraph B.surface a:=
    catalogCurve_graph B hc h (shortBasedWords a) E
  obtain ⟨w,hpw⟩:=mem_iUnion.mp
    (show B.surface.project p∈⋃w:axialWords (shortBasedWords a),closedWordTrace B.surface w.val from hp.2)
  let c:=wordCluster B hc h (shortBasedWords a) E w
  have hpC:p∈B.surface.project ⁻¹' carrier B (clusterCurves B hc h (shortBasedWords a) E c):=by
    apply mem_iUnion₂.mpr
    refine ⟨closedWordClass B.surface hc h B.curves (shortBasedWords a) E w,
      wordClass_mem_cluster B hc h (shortBasedWords a) E w,?_⟩
    rwa [closedWordClass_trace B.surface hc h B.curves (shortBasedWords a) E w]
  rcases cluster_dichotomy B hc h (shortBasedWords a) E c with hn | ⟨gamma,hAnn,hSimple⟩
  · have hSelected:=WP.V5.Local.GraphOrbits.trace_cluster_component_hull_eq_support B hc
      (catalogCurve B hc h (shortBasedWords a) E) c
      (clusterSupport B hc h (shortBasedWords a) E SP c hn) p hpC
    rw [hUnion] at hSelected
    exact ⟨⟨c,hn⟩,hSelected.symm.trans hImage⟩
  · have hEmpty:=WP.V5.Local.AnnularHull.annular_cluster_component_hull_empty B hc l
      (catalogCurve B hc h (shortBasedWords a) E) c gamma hAnn hSimple p hpC
    rw [hUnion] at hEmpty
    rw [hEmpty,image_empty] at hImage
    exact False.elim ((actualImage_nonempty B l F z hz).ne_empty hImage.symm)

theorem native_tuple_in_ambient {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S)) :
    ∀i,a i∈sourceDeck B.surface:=by
  intro i
  have hi:=ha i
  rw [WP.V5.ActualCutFibre.actual_sourceDeck (sourceGroup B.surface h) l F z HF hs hd hz] at hi
  exact subgroupPSL_le (sourceGroup B.surface h)
    (WP.V5.ActualCutFibre.cutStabilizer (sourceGroup B.surface h) l F z) hi

/-- The real primitive-root family is produced inside the proof, on the
SAME original ambient deck group. Full-support is a tested input event,
not a new classical source assumption or defining field. -/
theorem full_selects_original_carrier {j:ℕ} (a:Fin j→PSL2) (ha:∀i,a i∈sourceDeck (S))
    (hFull:wordHullFillsDomain (S) a) :
    ∃E:WordRootFamily (sourceGroup B.surface h) (shortBasedWords a),
      ∃t:SupportCluster B hc h (shortBasedWords a) E,
        filledInterior B hc h (shortBasedWords a) E SP t=actualImage B l F z:=by
  have haG:=native_tuple_in_ambient B hc h l F hs hd z hz a ha
  obtain ⟨E⟩:=exists_wordRootFamily (sourceGroup B.surface h) (shortBasedWords a)
    (fun w hw=>shortBasedWords_mem_group a _ haG w hw)
  exact ⟨E,full_selects_original_cluster B hc h l F hs hd z hz SP a ha E hFull⟩
end WP.V5.CutFullSupport
