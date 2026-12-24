import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.Failure
import Papers.WP.Proof.Geometry.ActualExteriorArc.PhysicalLength

/-! The first genuine exterior arc in the same source cut, as used in the
moving-edge conditional isolation argument preceding (K.11). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z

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
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance movingEdgeExteriorDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance movingEdgeExteriorFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

/-- Failure of the actual simultaneous marked neighborhoods produces a
simple exterior geodesic arc of physical length less than 2R. Both ends
land on the original labeled waists and the interior avoids every marked
closed pants core. The full lifted minimizing pair is retained for the
subsequent returning and connecting arc cases. -/
theorem moving_edge_first_exterior_arc_of_failure
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (R : ℝ)
    (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _ => R))) :
    ∃ C D : selectedComponents l.group F z, C ≠ D ∧
      ∃ (i j : Fin k) (γ η : l.group) (a : ℝ → ℍ) (ℓ : ℝ),
        C.val.val = (fun x : ℍ => γ • x) '' cutComponent l.group F (z i) ∧
        D.val.val = (fun x : ℍ => η • x) '' cutComponent l.group F (z j) ∧
        (i = j → ((γ⁻¹ * η : l.group) : SL(2,ℝ)) ∉ pieceGroup l.group F (z i)) ∧
        0 < ℓ ∧ ℓ < 2*R ∧ Isometry a ∧
        a 0 ∈ frontier (componentClosure l.group F C.val) ∧
        a ℓ ∈ frontier (componentClosure l.group F D.val) ∧
        ((B).surface.project (a 0)) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)) ∧
        ((B).surface.project (a ℓ)) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)) ∧
        InjOn ((B).surface.project ∘ a) (Icc 0 ℓ) ∧
        eVariationOn ((B).surface.project ∘ a) (Icc 0 ℓ) = ENNReal.ofReal ℓ ∧
        (∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) ∧
        ∀ E H : selectedComponents l.group F z, E ≠ H →
          ∀ x ∈ componentClosure l.group F E.val, ∀ y ∈ componentClosure l.group F H.val,
            ℓ ≤ dist x y := by
  let HS₀ := physicalCut_simple A T AC o X κ hκ
  let HD₀ := physicalCut_disjoint A T AC o X κ hκ
  let hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀ HS₀
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀ HD₀
  have hComp (i : Fin k) : Nonempty (SameImageCompletionData
      (IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀ (z i) (hz i)) (Q (leaf i))) :=
    completion_at_original_component_image A T AC Cuts o X κ hκ l (leaf i) (z i) (hz i) (hY i)
  have hinj (i : Fin k) : InjOn (ambientMap l.group F (z i)) (coreImage l.group F (z i)) := by
    obtain ⟨e⟩ := hComp i
    exact ambient_core_injective_of_completion A T AC Cuts o X κ hκ l (leaf i) (z i) (hz i) e
      (actual_pants_leaf_point_injective A T AC Cuts o X κ hκ i (leaf i) (hleaf i))
  have hpair : Pairwise (fun i j => Disjoint
      (ambientMap l.group F (z i) '' coreImage l.group F (z i))
      (ambientMap l.group F (z j) '' coreImage l.group F (z j))) := by
    intro i j hij
    obtain ⟨ei⟩ := hComp i
    obtain ⟨ej⟩ := hComp j
    have hdis := actual_pants_leaf_closed_ranges_disjoint A T AC Cuts o X κ hκ leaf hleaf hij
    dsimp only at hdis
    rw [←ambient_core_range_of_completion A T AC Cuts o X κ hκ l (leaf i) (z i) (hz i) ei,
      ←ambient_core_range_of_completion A T AC Cuts o X κ hκ l (leaf j) (z j) (hz j) ej] at hdis
    exact Set.disjoint_left.mpr (fun q hi hj =>
      Set.disjoint_left.mp hdis ⟨q,hi,rfl⟩ ⟨q,hj,rfl⟩)
  obtain ⟨C₀,D₀,h₀,x₀,hx₀,y₀,hy₀,hShort⟩ :=
    short_pair_of_joint_neighborhood_failure l.group F z hz hpair R hFail
  obtain ⟨C,D,hCD,a,ℓ,hℓ,hShort,ha,hC,hD,hAvoid,hMin⟩ :=
    exists_shortest_selected_frontier_arc l.group F z hs hd hinj hpair C₀ D₀ h₀
      x₀ y₀ hx₀ hy₀ (2*R) hShort
  obtain ⟨i,γ,hγ⟩ := C.property
  obtain ⟨j,η,hη⟩ := D.property
  let u : ℍ := γ • z i
  let v : ℍ := η • z j
  have hu : u ∈ cutOpen l.group F := (cutOpen_invariant l.group F γ (z i)).mpr (hz i)
  have hv : v ∈ cutOpen l.group F := (cutOpen_invariant l.group F η (z j)).mpr (hz j)
  have huC : componentClosure l.group F C.val = pieceDomain l.group F u :=
    congrArg closure (hγ.trans (image_cutComponent l.group F γ (z i) (hz i)))
  have hvD : componentClosure l.group F D.val = pieceDomain l.group F v :=
    congrArg closure (hη.trans (image_cutComponent l.group F η (z j) (hz j)))
  obtain ⟨eC⟩ := completion_at_original_component_image A T AC Cuts o X κ hκ l
    (leaf i) u hu ((sourceImage_deck B hc l F (z i) (hz i) γ).trans (hY i))
  obtain ⟨eD⟩ := completion_at_original_component_image A T AC Cuts o X κ hκ l
    (leaf j) v hv ((sourceImage_deck B hc l F (z j) (hz j) η).trans (hY j))
  have hRet (hij : i = j) : ((γ⁻¹ * η : l.group) : SL(2,ℝ)) ∉
      pieceGroup l.group F (z i) := by
    intro hmem
    have hfix := (mem_pieceGroup_iff_stabilizes_component l.group F (z i) (γ⁻¹ * η)).mp hmem
    apply hCD
    apply Subtype.ext
    apply Subtype.ext
    rw [hγ, hη, ← hij]
    nth_rw 1 [← hfix]
    rw [Set.image_image]
    simp only [← mul_smul, mul_inv_cancel_left]
  have hTraceC := native_leaf_frontier_projects_to_waist A T AC Cuts o X κ hκ l
    leaf hleaf i u hu eC (a 0) (huC ▸ hC)
  have hTraceD := native_leaf_frontier_projects_to_waist A T AC Cuts o X κ hκ l
    leaf hleaf j v hv eD (a ℓ) (hvD ▸ hD)
  let Isom := sourceIsometry (B).surface hc l
  have hEq : (B).surface.project ∘ a = Isom ∘ (OrbitSurface.projection l.group ∘ a) := by
    ext x
    exact (sourceIsometry_projection (B).surface hc l (a x)).symm
  refine ⟨C,D,hCD,i,j,γ,η,a,ℓ,hγ,hη,hRet,hℓ,hShort,ha,hC,hD,hTraceC,hTraceD,?_,?_,?_,hMin⟩
  · rw [hEq]
    exact Isom.injective.comp_injOn (shortest_line_projected_closed_injective l.group F z hs hd
      C D hCD a ha ℓ hℓ hC ((componentClosure_closed l.group F D.val).frontier_subset hD) hMin)
  · rw [hEq]
    have hLength := projected_geodesic_variation l.group a ha 0 ℓ
    rw [sub_zero] at hLength
    convert hLength using 1
    simp only [eVariationOn,Function.comp_apply,Isom.isometry.edist_eq]
  · intro t ht e hbad
    obtain ⟨eComp⟩ := hComp e
    rw [←ambient_core_range_of_completion A T AC Cuts o X κ hκ l (leaf e) (z e) (hz e) eComp,
      closed_core_image_eq_projection] at hbad
    obtain ⟨q,⟨p,hp,rfl⟩,hpEq⟩ := hbad
    let E := originalSelectedComponent l.group F z hz e
    have hpE : p ∈ componentClosure l.group F E.val := by
      rw [originalSelectedComponent_closure]
      exact hp
    apply selected_core_point_ne_avoiding_internal l.group F z a ℓ hAvoid E p hpE t ht
    exact Isom.injective (hpEq.trans (sourceIsometry_projection (B).surface hc l (a t)).symm)

end WP.V5.Stage1.LeafNeighborhood
