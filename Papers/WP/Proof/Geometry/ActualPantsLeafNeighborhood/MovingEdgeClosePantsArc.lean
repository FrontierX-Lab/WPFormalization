import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeExteriorArc
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.MarkedEndpointMinimum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafGenerators
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.ExteriorArc
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

/-- A close but disjoint pair of physical pants gives a short exterior
arc from the prescribed old waist. The terminal waist can be that of
the competitor or an intervening selected waist. -/
theorem moving_edge_close_physical_pants_exterior_arc
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i j : Fin k) (hij : i ≠ j) (R : ℝ)
    (hNear : ∃ p ∈ range (Q (leaf i)).point, ∃ q ∈ range (Q (leaf j)).point, dist p q < R) :
    ∃ (d : Fin k) (a : ℝ → ℍ) (ℓ : ℝ),
      0 < ℓ ∧ ℓ < R ∧ Isometry a ∧
      (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∧
      (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ d)) ∧
      InjOn ((B).surface.project ∘ a) (Icc 0 ℓ) ∧
      eVariationOn ((B).surface.project ∘ a) (Icc 0 ℓ) = ENNReal.ofReal ℓ ∧
      (∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) := by
  let HS₀ := physicalCut_simple A T AC o X κ hκ
  let HD₀ := physicalCut_disjoint A T AC o X κ hκ
  let hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀ HS₀
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀ HD₀
  let E := sourceIsometry (B).surface hc l
  have hComp (e : Fin k) : Nonempty (SameImageCompletionData
      (IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀ (z e) (hz e)) (Q (leaf e))) :=
    completion_at_original_component_image A T AC Cuts o X κ hκ l (leaf e) (z e) (hz e) (hY e)
  have hinj (e : Fin k) : InjOn (ambientMap l.group F (z e)) (coreImage l.group F (z e)) := by
    obtain ⟨D⟩ := hComp e
    exact ambient_core_injective_of_completion A T AC Cuts o X κ hκ l (leaf e) (z e) (hz e) D
      (actual_pants_leaf_point_injective A T AC Cuts o X κ hκ e (leaf e) (hleaf e))
  have hRange (e : Fin k) : E '' closure (ambientComponentImage l.group F (z e)) =
      range (Q (leaf e)).point := by
    obtain ⟨D⟩ := hComp e
    rw [RegionCompletion.closure_ambientComponentImage l.group F (z e) (hz e) hs hd,
      ← closed_core_image_eq_projection]
    exact ambient_core_range_of_completion A T AC Cuts o X κ hκ l (leaf e) (z e) (hz e) D
  have hPair : Pairwise (fun i j => Disjoint
      (ambientMap l.group F (z i) '' coreImage l.group F (z i))
      (ambientMap l.group F (z j) '' coreImage l.group F (z j))) := by
    intro i j hne
    rw [closed_core_image_eq_projection, closed_core_image_eq_projection,
      ← RegionCompletion.closure_ambientComponentImage l.group F (z i) (hz i) hs hd,
      ← RegionCompletion.closure_ambientComponentImage l.group F (z j) (hz j) hs hd,
      ← Set.disjoint_image_iff E.injective, hRange i, hRange j]
    exact actual_pants_leaf_closed_ranges_disjoint A T AC Cuts o X κ hκ leaf hleaf hne
  have hNear' : ∃ p ∈ closure (ambientComponentImage l.group F (z i)),
      ∃ q ∈ closure (ambientComponentImage l.group F (z j)), dist p q < R := by
    rw [← hRange i, ← hRange j] at hNear
    obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,hpq⟩ := hNear
    exact ⟨p,hp,q,hq,(E.isometry.dist_eq p q) ▸ hpq⟩
  obtain ⟨C,D,_,⟨γ,hγ⟩,a,ℓ,hℓ,hShort,ha,hC,hD,hInj,hAvoid⟩ :=
    exists_shortest_frontier_arc_from_close_marked_pair l.group F z hs hd hz hinj hPair i j hij R hNear'
  obtain ⟨d,η,hη⟩ := D.property
  let u := γ • z i
  let v := η • z d
  have hu : u ∈ cutOpen l.group F := (cutOpen_invariant l.group F γ (z i)).mpr (hz i)
  have hv : v ∈ cutOpen l.group F := (cutOpen_invariant l.group F η (z d)).mpr (hz d)
  have huC : componentClosure l.group F C.val = pieceDomain l.group F u :=
    congrArg closure (hγ.trans (image_cutComponent l.group F γ (z i) (hz i)))
  have hvD : componentClosure l.group F D.val = pieceDomain l.group F v :=
    congrArg closure (hη.trans (image_cutComponent l.group F η (z d) (hz d)))
  obtain ⟨eC⟩ := completion_at_original_component_image A T AC Cuts o X κ hκ l
    (leaf i) u hu ((sourceImage_deck B hc l F (z i) (hz i) γ).trans (hY i))
  obtain ⟨eD⟩ := completion_at_original_component_image A T AC Cuts o X κ hκ l
    (leaf d) v hv ((sourceImage_deck B hc l F (z d) (hz d) η).trans (hY d))
  have hTraceC := native_leaf_frontier_projects_to_waist A T AC Cuts o X κ hκ l
    leaf hleaf i u hu eC (a 0) (huC ▸ hC)
  have hTraceD := native_leaf_frontier_projects_to_waist A T AC Cuts o X κ hκ l
    leaf hleaf d v hv eD (a ℓ) (hvD ▸ hD)
  have hEq : (B).surface.project ∘ a = E ∘ (OrbitSurface.projection l.group ∘ a) := by
    ext t
    exact (CoherentLift.sourceIsometry_projection (B).surface hc l (a t)).symm
  refine ⟨d,a,ℓ,hℓ,hShort,ha,hTraceC,hTraceD,?_,?_,?_⟩
  · rw [hEq]
    exact E.injective.comp_injOn hInj
  · rw [hEq]
    have hLength := projected_geodesic_variation l.group a ha 0 ℓ
    rw [sub_zero] at hLength
    convert hLength using 1
    simp only [eVariationOn, Function.comp_apply, E.isometry.edist_eq]
  · intro t ht e hbad
    rw [← hRange e, RegionCompletion.closure_ambientComponentImage l.group F (z e) (hz e) hs hd] at hbad
    obtain ⟨q,⟨p,hp,rfl⟩,hpEq⟩ := hbad
    let C₀ := originalSelectedComponent l.group F z hz e
    have hpC : p ∈ componentClosure l.group F C₀.val := by
      rw [originalSelectedComponent_closure]
      exact hp
    apply selected_core_point_ne_avoiding_internal l.group F z a ℓ hAvoid C₀ p hpC t ht
    exact E.injective (hpEq.trans (CoherentLift.sourceIsometry_projection (B).surface hc l (a t)).symm)

end WP.V5.Stage1.LeafNeighborhood
