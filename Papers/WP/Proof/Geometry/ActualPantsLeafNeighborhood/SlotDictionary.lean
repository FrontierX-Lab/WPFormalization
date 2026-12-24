import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.NativeCompletion
import Papers.WP.Proof.Geometry.ActualFiniteCutCompletion.CommonCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.LeafNeighborhood
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance slotDictionaryDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance slotDictionaryFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀

/-- Formal-slot labels agree on the SAME actual ordered cut. Distinct slots
are never collapsed merely because their ambient primitive labels agree. -/
theorem native_completion_slot_label (c : Fin (T.cut o).components)
    (z : ℍ) (hz : z∈cutOpen l.group F)
    (e : SameImageCompletionData (Q z hz) (R c)) (j : Fin (Q z hz).model.boundaries) :
    (Q z hz).primitiveProjection ((Q z hz).boundary.curve j)=
      (R c).primitiveProjection ((R c).boundary.curve (IntrinsicCompletion.slotEquiv e j)) := by
  let E:=primitiveEquiv (B).surface hc (B).curves l
  let a:=(Q z hz).primitiveProjection ((Q z hz).boundary.curve j)
  let b:=(R c).primitiveProjection ((R c).boundary.curve (IntrinsicCompletion.slotEquiv e j))
  have ha : E a∈F := by
    change E (E.symm (IntrinsicBoundary.ambientPrimitiveImage l.group F z hz HS HD
      ((IntrinsicBoundary.boundaryRealization l.group F z hz
        (source_lift_finite_area (B).surface hc l) HS HD).curve j)))∈F
    rw [Equiv.apply_symm_apply]
    exact ActualCompletion.native_boundary_label_mem B hc l F HS HD z hz j
  have hb : E b∈F := by
    change primitiveEquiv (B).surface hc (B).curves l
      ((R c).primitiveProjection ((R c).boundary.curve (IntrinsicCompletion.slotEquiv e j)))∈F
    rw [(Cuts.cut o X κ hκ).boundary_eq]
    exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr
      ⟨((Cuts.cut o X κ hκ).halfSideEquiv c (IntrinsicCompletion.slotEquiv e j)).val.1,
        Finset.mem_univ _,rfl⟩,rfl⟩
  have htrace : (B).curves.trace a=(B).curves.trace b :=
    IntrinsicCompletion.slotEquiv_ambient_trace e j
  by_contra hne
  have hne' : E a≠E b := fun h=>hne (E.injective h)
  have hdis := (PrimitiveTransport.primitiveEquiv_disjoint_iff (B).surface hc (B).curves l a b).mp
    (HD _ ha _ hb hne')
  obtain ⟨x,hx⟩:=WP.Critical.PantsCluster.primitive_trace_nonempty B a
  exact Set.disjoint_left.mp hdis hx (htrace ▸ hx)

/-- Physical periods, including both incidences of a paired cut edge,
are retained by the same complete formal-slot bijection. -/
theorem native_completion_slot_length (c : Fin (T.cut o).components)
    (z : ℍ) (hz : z∈cutOpen l.group F)
    (e : SameImageCompletionData (Q z hz) (R c)) (j : Fin (Q z hz).model.boundaries) :
    (Q z hz).model.curves.length ((Q z hz).boundary.curve j)=
      (R c).model.curves.length ((R c).boundary.curve (IntrinsicCompletion.slotEquiv e j)) := by
  rw [←(Q z hz).length_preserved,←(R c).length_preserved,
    native_completion_slot_label A T AC Cuts o X κ hκ l c z hz e j]

end WP.V5.Stage1.LeafNeighborhood
