import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.SlotDictionary
import Papers.WP.Proof.Geometry.ActualCorePI1.PieceGroupMap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.LeafNeighborhood
open WP.RandomGeometry
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.External.PantsCluster WP.Critical.PantsCluster WP.Critical.ShortConfiguration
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
local instance pantsDictionaryDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance pantsDictionaryFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "HF" => source_lift_finite_area (BorderedGeometry.surface (A.model g n X)) hc l
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀

/-- Original true leaf incidence gives its full physical area via the
original component dictionary and Gauss--Bonnet, not via its perimeter. -/
theorem original_pants_leaf_area (i : Fin k) (c : Fin (T.cut o).components)
    (h : PantsLeafData (T.cut o) i c) :
    (R c).model.surface.area univ=ENNReal.ofReal (2*Real.pi) := by
  have hg : (R c).model.genus=0:=((Cuts.cut o X κ hκ).genus_eq c).trans h.genus_zero
  have ha : (R c).model.cusps=2 := by
    have he:=Nat.card_congr ((Cuts.cut o X κ hκ).cuspEquiv c)
    simpa only [Nat.card_fin] using he.trans (pantsLeaf_cusp_card (T.cut o) i c h)
  have hb:=actual_pants_leaf_one_boundary A T AC Cuts o X κ hκ i c h
  have he:=(R c).model.euler_eq
  have hneg : (R c).model.negativeEuler=1:=by omega
  rw [(R c).model.gauss_bonnet,hneg]
  simp only [Nat.cast_one,mul_one]

/-- SAME WHOLE native closed-core topology, ONE complete formal boundary,
and actual core area2π. No native genus/cusp number is inferred from the
old numeric labels: that separate geometric end recognition is not claimed. -/
theorem native_pants_whole_dictionary (i : Fin k) (c : Fin (T.cut o).components)
    (h : PantsLeafData (T.cut o) i c)
    (z : ℍ) (hz : z∈cutOpen l.group F)
    (hY : sourceImage B hc l F z=(R c).point '' intrinsicInterior (R c).model)
    (e : SameImageCompletionData (Q z hz) (R c)) :
    HasPantsTopology (Q z hz).model ∧
      (Q z hz).model.boundaries=1 ∧
      (Q z hz).model.surface.area univ=ENNReal.ofReal (2*Real.pi) ∧
      (OriginalBD.borderedGeometry l.group F z hz HF HS HD).boundaries=1 ∧
      (OriginalBD.borderedGeometry l.group F z hz HF HS HD).surface.area univ=
        ENNReal.ofReal (2*Real.pi) := by
  have hp : HasPantsTopology (Q z hz).model:=sameImageCompletion_hasPantsTopology e
    (actual_pants_leaf_hasPantsTopology A T AC Cuts o X κ hκ i c h)
  have hb : (Q z hz).model.boundaries=1 := by
    have he:=Fintype.card_congr (IntrinsicCompletion.slotEquiv e)
    have he' : (Q z hz).model.boundaries=(R c).model.boundaries :=
      (Fintype.card_fin _).symm.trans (he.trans (Fintype.card_fin _))
    exact he'.trans (actual_pants_leaf_one_boundary A T AC Cuts o X κ hκ i c h)
  have hQY : (Q z hz).point '' intrinsicInterior (Q z hz).model=
      (R c).point '' intrinsicInterior (R c).model := by
    dsimp only [IntrinsicULift.sourceFiniteCutPiece]
    rw [IntrinsicULift.sourcePiece_image]
    change (sourceIsometry (B).surface hc l) '' (closedPieceAmbientMap l.group F z ''
      intrinsicInterior (OriginalBD.borderedGeometry l.group F z hz HF HS HD))=_
    rw [IntrinsicBoundary.ambient_image_interior]
    exact hY
  have harea : (Q z hz).model.surface.area univ=ENNReal.ofReal (2*Real.pi) := by
    rw [←(IntrinsicULift.sourceFiniteCutPiece_region B hc l F₀ HS₀ HD₀ z hz).area_image,
      hQY,(Cuts.region o X κ hκ c).area_image]
    exact original_pants_leaf_area A T AC Cuts o X κ hκ i c h
  have hnative : (OriginalBD.borderedGeometry l.group F z hz HF HS HD).surface.area univ=
      ENNReal.ofReal (2*Real.pi) := by
    change (IntrinsicULift.liftSurface.{u}
      (OriginalBD.borderedGeometry l.group F z hz HF HS HD).surface).area univ=_ at harea
    rwa [IntrinsicULift.liftSurface_area_univ] at harea
  exact ⟨hp,hb,harea,hb,hnative⟩

/-- The complete native physical slot carries precisely the original waist
period, regardless of other equal numerical waist lengths in the family. -/
theorem native_leaf_waist_period
    (leaf : Fin k→Fin (T.cut o).components)
    (hleaf : ∀i,PantsLeafData (T.cut o) i (leaf i))
    (i : Fin k) (z : ℍ) (hz : z∈cutOpen l.group F)
    (e : SameImageCompletionData (Q z hz) (R (leaf i)))
    (j : Fin (Q z hz).model.boundaries) :
    (Q z hz).model.curves.length ((Q z hz).boundary.curve j)=H.length (κ i) := by
  rw [native_completion_slot_length A T AC Cuts o X κ hκ l (leaf i) z hz e j]
  exact actual_pants_leaf_waist_length A T X (Cuts.cut o X κ hκ) leaf hleaf i _

/-- Every actual native frontier lift projects onto the ORIGINAL physical
waist with its original edge label, through the SAME completion triangle. -/
theorem native_leaf_frontier_projects_to_waist
    (leaf : Fin k→Fin (T.cut o).components)
    (hleaf : ∀i,PantsLeafData (T.cut o) i (leaf i))
    (i : Fin k) (z : ℍ) (hz : z∈cutOpen l.group F)
    (e : SameImageCompletionData (Q z hz) (R (leaf i)))
    (x : ℍ) (hx : x∈frontier (pieceDomain l.group F z)) :
    (B).surface.project x∈(B).curves.trace (A.primitiveEquiv g n X (κ i)) := by
  let p:=(Q z hz).model.surface.project x
  have hp : p∈intrinsicBoundary (Q z hz).model:=⟨x,hx,rfl⟩
  have he : (R (leaf i)).point (e.point p)=(B).surface.project x :=
    (e.ambient p).trans (CorePI1.sourceCutPoint_project B hc l F HS HD z hz x
      ((pieceDomain_closed l.group F z).frontier_subset hx))
  rw [←CutNeighborhood.actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf i]
  exact ⟨e.point p,(e.boundary p).mp hp,he⟩

end WP.V5.Stage1.LeafNeighborhood
