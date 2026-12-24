import Papers.WP.Proof.Local.PreassignedCut.NativeComponents
import Papers.WP.Proof.Local.PreassignedCut.TraceCatalogue
import Papers.WP.Proof.Local.JointPerimeter.AtFrame
import Papers.WP.Proof.Local.CarrierCut.Catalogue
import Papers.WP.Proof.Local.SupportCreator.Bounded
import Papers.WP.Proof.Local.IntrinsicLift.Inclusion
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.FiniteCut
import Papers.WP.Proof.Local.SelectedSupport.Forward
import Papers.WP.Proof.Local.CoreSL.TraceCut

/-! Native full tuples produce the actual ambient physical carrier budget;
complete boundary-trace membership returns it to PREASSIGNED cut edges. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Local.NativeCoreEmbedding WP.V5.Local.NativeWordHull WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.SupportConjugation WP.V5.Local.BoundaryWords
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SelectedSupport WP.V5.Local.SupportEvent WP.V5.Local.CoreSL
open WP.V5.Stage1.FinitePrimitive WP.V5.SupportCreator WP.V5.CarrierCut WP.V5.IntrinsicLift
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion

section Native
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance budgetDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance budgetFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z∈cutOpen l.group F)
local notation "HF" => source_lift_finite_area B.surface hc l
local notation "S" => finiteCutQuotientSurface l.group HF F hs hd z hz
local notation "BC" => OriginalBD.borderedGeometry l.group F z hz HF hs hd

theorem source_native_deck_le : sourceDeck S ≤ sourceDeck B.surface := by
  have hmap:=native_deck_map_le S B.surface hc (sourcePoint B hc l F hs hd z hz) 1
    (pieceDomain_interior_nonempty l.group F z hz)
    (fun x hx=>by rw [one_smul];exact sourcePoint_project B hc l F hs hd z hz x hx)
  intro g hg
  have hm:=hmap (show g∈(sourceDeck S).map (MulAut.conj (1:PSL2)).toMonoidHom from
    ⟨g,hg,by simp only [MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe,MulAut.conj_apply,
      one_mul,inv_one,mul_one]⟩)
  exact hm

/-- ANY genuine finite-cut native full tuple selects an actual nonannular
ambient word cluster with the same fixed physical component. -/
theorem source_full_physical_support (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) (hS : DeckRegularity S)
    (hCore : (finiteCutQuotientSurface l.group HF F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group HF F hs hd z hz)))
    {j : ℕ} (a : Fin j→PSL2) (ha : ∀i,a i∈sourceDeck S)
    (hFull : wordHullFillsDomain S a) : physicalWordSupport B hc h SP (sourceImage B hc l F z) a := by
  have haG : ∀i,a i∈sourceDeck B.surface:=fun i=>source_native_deck_le B hc l F hs hd z hz (ha i)
  obtain ⟨E⟩:=exists_wordRootFamily (sourceGroup B.surface h) (shortBasedWords a)
    (fun w hw=>shortBasedWords_mem_group a _ haG w hw)
  obtain ⟨p,hp,hImage⟩:=source_full_ambient_hull B hc l F hs hd z hz hS hCore a ha hFull
  have hUnion : (⋃i,B.curves.trace (catalogCurve B hc h (shortBasedWords a) E i))=
      wordGraph B.surface a := catalogCurve_graph B hc h (shortBasedWords a) E
  obtain ⟨w,hpw⟩:=mem_iUnion.mp
    (show B.surface.project p∈⋃w:axialWords (shortBasedWords a),closedWordTrace B.surface w.val from hp.2)
  let c:=wordCluster B hc h (shortBasedWords a) E w
  have hpC : p∈B.surface.project ⁻¹' carrier B (clusterCurves B hc h (shortBasedWords a) E c) := by
    apply mem_iUnion₂.mpr
    refine ⟨closedWordClass B.surface hc h B.curves (shortBasedWords a) E w,
      wordClass_mem_cluster B hc h (shortBasedWords a) E w,?_⟩
    rwa [closedWordClass_trace B.surface hc h B.curves (shortBasedWords a) E w]
  refine ⟨E,?_⟩
  rw [filledImages_word_catalog]
  rcases cluster_dichotomy B hc h (shortBasedWords a) E c with hn | ⟨gamma,hAnn,hSimple⟩
  · have he:=GraphOrbits.trace_cluster_component_hull_eq_support B hc
      (catalogCurve B hc h (shortBasedWords a) E) c
      (clusterSupport B hc h (shortBasedWords a) E SP c hn) p hpC
    rw [hUnion] at he
    exact ⟨⟨c,hn⟩,hImage.symm.trans he⟩
  · have he:=AnnularHull.annular_cluster_component_hull_empty B hc l
      (catalogCurve B hc h (shortBasedWords a) E) c gamma hAnn hSimple p hpC
    rw [hUnion] at he
    rw [he,image_empty] at hImage
    have hne : (sourceImage B hc l F z).Nonempty := by
      rw [sourceImage_eq B hc l F z]
      exact ⟨B.surface.project z,z,mem_cutComponent l.group F z hz,rfl⟩
    exact False.elim (hne.ne_empty hImage.symm)

/-- The complete native cover is not assumed finite: the perimeter budget
is obtained on the SAME bounded supporting piece in the original ambient. -/
theorem source_full_bounded_image (h : DeckRegularity B.surface) (hS : DeckRegularity S)
    (hCore : (finiteCutQuotientSurface l.group HF F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group HF F hs hd z hz)))
    {j : ℕ} (a : Fin j→PSL2) (ha : ∀i,a i∈sourceDeck S)
    (hFull : wordHullFillsDomain S a) (x : ℍ) (R0 : ℝ) (hR : 0≤R0)
    (hDist : ∀i,dist x (a i • x)≤R0) :
    BoundedSupportImage B hc h l R0 j (sourceImage B hc l F z) := by
  have he:=source_full_physical_support B hc l F hs hd z hz h (originalSupportingPieces B hc l)
    hS hCore a ha hFull
  obtain ⟨E,he⟩:=he
  rw [filledImages_word_catalog] at he
  obtain ⟨s,hsY⟩:=he
  exact ⟨shortBasedWords a,E,s,hsY,
    WP.V5.JointPerimeter.tuple_support_perimeter_at_le B hc h l a E x R0 hR hDist s⟩

end Native

/-- A primitive trace entirely contained in a complete finite actual simple
cut belongs to that exact source catalogue. No matching is supplied. -/
theorem source_primitive_mem_cut (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (F : Finset B.curves.Primitive)
    (hs : ∀c∈F,SimpleTrace B c)
    (hd : ∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d))
    (gamma : B.curves.Primitive) (hg : B.curves.trace gamma⊆carrier B F) : gamma∈F := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let e:=primitiveEquiv B.surface hc B.curves l
  have hm:=primitive_mem_cut_of_axis_subset l.group (cutClasses B.surface hc B.curves l F)
    (WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l F hs)
    (WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l F hd)
    (axisToSL B.surface l (B.curves.representative gamma)) (by
      intro x hx
      rw [upstairsCut_eq B.surface hc B.curves l F]
      exact hg ⟨x,hx,rfl⟩)
  change e gamma∈F.map e.toEmbedding at hm
  obtain ⟨delta,hdF,he⟩:=Finset.mem_map.mp hm
  exact e.injective he ▸ hdF

/-- Full physical frontier catalogue, before any comparison of slot counts. -/
lemma boundaryCatalogue_frontier (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B)
    (QD : IntrinsicRegionData B Q) :
    frontier (Q.point '' intrinsicInterior Q.model)=carrier B (boundaryCatalogue B Q) := by
  rw [QD.frontier_image]
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    exact mem_iUnion₂.mpr ⟨Q.primitiveProjection (Q.boundary.curve i),
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩
  · intro hp
    obtain ⟨gamma,hg,hp⟩:=mem_iUnion₂.mp hp
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hg
    exact mem_iUnion.mpr ⟨i,hp⟩

/-- Every edge of a PREASSIGNED actual star cut is matched to the bounded
same-Y catalogue by entire primitive-trace membership. Neither equal periods,
labels nor perimeters are assumed; loops retain both actual formal sides. -/
theorem preassigned_edge_le_of_bounded_image
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n r : ℕ}
    (o : T.Orbit g n r) (X : G.Moduli g n (fun _=>0))
    (kappa : Fin r→H.Primitive g n X) (hkappa : T.orbitMem o X kappa)
    (C : CutComponentRealization A T o X kappa hkappa) (c : Fin (T.cut o).components)
    (CD : IntrinsicRegionData (A.model g n X) (C.piece c))
    (hStar : ∀e,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c)
    (h : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) (R0 : ℝ) (j : ℕ)
    (hb : BoundedSupportImage (A.model g n X) (AC.complete_domain g n X) h l R0 j
      ((C.piece c).point '' intrinsicInterior (C.piece c).model)) (e : Fin r) :
    H.length (kappa e)≤4*R0*(2*(j:ℝ)+(2*(j:ℝ))^2) := by
  obtain ⟨W,D,s,hY,hperim⟩:=hb
  let B:=A.model g n X
  let Q:=clusterSupport B (AC.complete_domain g n X) h W D
    (originalSupportingPieces B (AC.complete_domain g n X) l) s.val s.property
  obtain ⟨b,hb⟩:=hStar e
  let i:Fin (C.piece c).model.boundaries:=(C.halfSideEquiv c).symm ⟨(e,b),hb⟩
  have hi : ((C.halfSideEquiv c i).val.1)=e := by
    exact congrArg (fun t:{t:Fin r×Fin 2 // (T.cut o).edgeVertex t=c}=>t.val.1)
      ((C.halfSideEquiv c).apply_symm_apply ⟨(e,b),hb⟩)
  have hclass : (C.piece c).primitiveProjection ((C.piece c).boundary.curve i)=
      A.primitiveEquiv g n X (kappa e) := by rw [C.boundary_eq,hi]
  have hTrace : B.curves.trace (A.primitiveEquiv g n X (kappa e))⊆
      frontier (Q.piece.point '' intrinsicInterior Q.piece.model) := by
    intro p hp
    have hfr : p∈frontier ((C.piece c).point '' intrinsicInterior (C.piece c).model) := by
      rw [CD.frontier_image]
      exact mem_iUnion.mpr ⟨i,hclass.symm ▸ hp⟩
    rw [hY] at hfr
    exact hfr
  rw [boundaryCatalogue_frontier B Q.piece Q.region] at hTrace
  have hm:=source_primitive_mem_cut B (AC.complete_domain g n X) l (boundaryCatalogue B Q.piece)
    (boundaryCatalogue_simple B Q.piece)
    (fun gamma hg delta hd hne=>boundaryCatalogue_disjoint B Q.piece Q.boundary gamma delta hg hd hne)
    (A.primitiveEquiv g n X (kappa e)) hTrace
  obtain ⟨q,_,hq⟩:=Finset.mem_image.mp hm
  calc
    _ = B.curves.length (A.primitiveEquiv g n X (kappa e)) := (A.length_eq g n X _).symm
    _ = Q.piece.model.curves.length (Q.piece.boundary.curve q) := by
      rw [←hq,Q.piece.length_preserved]
    _ ≤ boundaryLength Q.piece.boundary := Finset.single_le_sum
      (fun t _=>(Q.piece.model.curves.representative (Q.piece.boundary.curve t)).period_pos.le)
      (Finset.mem_univ q)
    _ ≤ _ := hperim

end WP.V5.PreassignedCut
