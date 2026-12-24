import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.AtImage
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.SlotDictionary
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! A repeated tightened geodesic can retain two physical boundary incidences
of one actual cut component. The label is recorded twice, via opposite lifts. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Stage1.LeafGenerators
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut IntrinsicBoundary MarkedCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance movingCoincidentIncidencesDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance movingCoincidentIncidencesFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "E" => primitiveEquiv (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "HF" => source_lift_finite_area (BorderedGeometry.surface (A.model g n X)) hc l
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀

/-- The two signed lifts of one cuff into the same genuine native component
supply both original graph half-sides, even with a single primitive label. -/
theorem moving_edge_coincident_cuff_both_actual_half_sides
    (c : Fin (T.cut o).components) (x : ℍ) (hx : x ∈ cutOpen l.group F)
    (hImage : sourceImage B hc l F x = (R c).point '' intrinsicInterior (R c).model)
    (i : Fin k) (p q : BoundaryCutLift l.group F x)
    (hp : p.val.1.val = E (A.primitiveEquiv g n X (κ i)))
    (hq : q.val.1.val = E (A.primitiveEquiv g n X (κ i)))
    (hOpp : cutLiftSide l.group x p.val.1.val p.val.2 ≠
      cutLiftSide l.group x q.val.1.val q.val.2) :
    ∀ b : Fin 2, (T.cut o).edgeVertex (i,b) = c := by
  obtain ⟨e⟩ := completion_at_original_component_image A T AC Cuts o X κ hκ l c x hx hImage
  let I := physicalIndex l.group F x hx HF HS HD
  let J := IntrinsicCompletion.slotEquiv e
  let S := (Cuts.cut o X κ hκ).halfSideEquiv c
  let j (r : BoundaryCutLift l.group F x) : Fin (Q x hx).model.boundaries :=
    I.symm (boundaryCutLiftComponent l.group F x r)
  have hIndex (r : BoundaryCutLift l.group F x) :
      I (j r) = boundaryCutLiftComponent l.group F x r := I.apply_symm_apply _
  have hLabel (r : BoundaryCutLift l.group F x)
      (hr : r.val.1.val = E (A.primitiveEquiv g n X (κ i))) : (S (J (j r))).val.1 = i := by
    let d := boundaryComponentLift l.group F HS HD x hx (I (j r))
    have hd : boundaryCutLiftComponent l.group F x d = boundaryCutLiftComponent l.group F x r :=
      (boundaryComponentLift_spec l.group F HS HD x hx (I (j r))).trans (hIndex r)
    have hSame := signature_eq_of_component l.group F HS HD x hx d r hd
    have hClass : d.val.1.val = r.val.1.val :=
      congrArg (fun s : F × Bool => s.1.val) hSame
    have hProj := boundary_projection_original l.group F x hx HF HS HD (j r)
    change ambientPrimitiveImage l.group F x hx HS HD
      ((boundaryRealization l.group F x hx HF HS HD).curve (j r)) = d.val.1.val at hProj
    have hTransport := native_completion_slot_label A T AC Cuts o X κ hκ l c x hx e (j r)
    rw [(Cuts.cut o X κ hκ).boundary_eq] at hTransport
    change (E).symm (ambientPrimitiveImage l.group F x hx HS HD
      ((boundaryRealization l.group F x hx HF HS HD).curve (j r))) =
      A.primitiveEquiv g n X (κ ((S (J (j r))).val.1)) at hTransport
    rw [hProj,hClass,hr,Equiv.symm_apply_apply] at hTransport
    exact (T.orbit_injective o X κ hκ) ((A.primitiveEquiv g n X).injective hTransport.symm)
  have hj : j p ≠ j q := by
    intro h
    have hcc : boundaryCutLiftComponent l.group F x p = boundaryCutLiftComponent l.group F x q := by
      rw [← hIndex p,← hIndex q,h]
    exact hOpp (congrArg Prod.snd (signature_eq_of_component l.group F HS HD x hx p q hcc))
  let b₀ := (S (J (j p))).val.2
  let b₁ := (S (J (j q))).val.2
  have h₀ : (T.cut o).edgeVertex (i,b₀) = c := by
    have h := (S (J (j p))).property
    change (T.cut o).edgeVertex ((S (J (j p))).val.1,b₀) = c at h
    rwa [hLabel p hp] at h
  have h₁ : (T.cut o).edgeVertex (i,b₁) = c := by
    have h := (S (J (j q))).property
    change (T.cut o).edgeVertex ((S (J (j q))).val.1,b₁) = c at h
    rwa [hLabel q hq] at h
  have hne : b₀ ≠ b₁ := by
    intro h
    apply hj
    apply J.injective
    apply S.injective
    apply Subtype.ext
    exact Prod.ext ((hLabel p hp).trans (hLabel q hq).symm) h
  intro b
  have hb : b = b₀ ∨ b = b₁ := by omega
  rcases hb with he | he
  · rwa [he]
  · rwa [he]

end WP.V5.Stage1.LeafNeighborhood
