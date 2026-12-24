import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeActualRootEuler
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeOldWaistNonloop
import Papers.WP.Proof.Critical.CutBoundedComponentRealization
import Papers.WP.Proof.Geometry.CarrierMonodromy.NonloopGenerators

/-! Read the Euler bound in the actual ordered augmented cut vertex. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

universe u v w uT
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.LeafNeighborhood

open WP WP.External WP.RandomGeometry WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.SourceLoops WP.V5.Stage1.StrongTrace
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k m : ℕ} (o : T.Orbit g n k) (p : T.Orbit g n m)
  (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (τ : Fin m → H.Primitive g n X) (hτ : T.orbitMem p X τ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance movingActualComplexityDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance movingActualComplexityFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X τ
local notation "HS₀" => physicalCut_simple A T AC p X τ hτ
local notation "HD₀" => physicalCut_disjoint A T AC p X τ hτ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X))
  hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X))
  hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics
local notation "Q" => (Cuts.cut p X τ hτ).piece

/-- Matching the same actual open piece determines the negative Euler
characteristic on the original ordered cut vertex. -/
theorem native_refined_root_negativeEuler_eq_actual_complexity
    (z : ℍ) (hzF : z ∈ cutOpen l.group F)
    (v : Fin (T.cut p).components)
    (hV : sourceImage B hc l F z = (Q v).point '' intrinsicInterior (Q v).model) :
    (OriginalBD.borderedGeometry l.group F z hzF (source_lift_finite_area (B).surface hc l)
      HS HD).negativeEuler = WP.complexity ((T.cut p).genus v) ((T.cut p).boundaryCount v) := by
  let Q' := IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀ z hzF
  have hIm : Q'.point '' intrinsicInterior Q'.model = sourceImage B hc l F z := by
    dsimp only [Q',IntrinsicULift.sourceFiniteCutPiece]
    rw [IntrinsicULift.sourcePiece_image]
    change sourceIsometry (B).surface hc l '' (closedPieceAmbientMap l.group F z '' intrinsicInterior
      (OriginalBD.borderedGeometry l.group F z hzF (source_lift_finite_area (B).surface hc l) HS HD)) = _
    rw [IntrinsicBoundary.ambient_image_interior]
    rfl
  have hArea : Q'.model.surface.area univ = (Q v).model.surface.area univ := by
    rw [← (IntrinsicULift.sourceFiniteCutPiece_region B hc l F₀ HS₀ HD₀ z hzF).area_image,
      hIm,hV,(Cuts.region p X τ hτ v).area_image]
  rw [Q'.model.gauss_bonnet,(Q v).model.gauss_bonnet] at hArea
  have hReal := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hArea
  have hNeg : Q'.model.negativeEuler = (Q v).model.negativeEuler := by
    exact_mod_cast (mul_left_cancel₀ (by positivity : (2:ℝ) * Real.pi ≠ 0) hReal)
  exact hNeg.trans (cutComponent_negativeEuler_eq_complexity (Cuts.cut p X τ hτ) v)

include hκ in
/-- The retained old waist and arc may lie on the frontier of the actual
augmented physical root. Its true ordered cut vertex has bounded surface
complexity from the exact core and ambient area comparison. -/
private theorem moving_edge_actual_refined_root_complexity_add_one_le_generators
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (R : (T.cut p).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (N : EmbeddedNetwork.{u,0} (B).surface.Point) [PreconnectedSpace N.support]
    (D : NeighborhoodData N) (hC : SpineCollars D) (z : ℍ)
    (hzN : (B).surface.project z ∈ N.support) (hzF : z ∈ cutOpen l.group F)
    (hNon : ¬IsCyclic (carrierSubgroup (B).surface hc l N.support z hzN))
    (hN : N.support ⊆ sourceImage B hc l F z ∪
      ⋃ i : Fin k, (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (hJ : essentialGeodesics B N D CY hc (sourceLoopStraightening (B) hc l) ⊆ F₀)
    (v : Fin (T.cut p).components)
    (hV : sourceImage B hc l F z = (Q v).point '' intrinsicInterior (Q v).model)
    (r : Finset SL(2,ℝ))
    (hr : Subgroup.closure (r : Set SL(2,ℝ)) =
      carrierSubgroup (B).surface hc l D.region z (interior_subset (D.support_interior hzN))) :
    WP.complexity ((T.cut p).genus v) ((T.cut p).boundaryCount v) + 1 ≤ r.card := by
  let hzD : (B).surface.project z ∈ D.region := interior_subset (D.support_interior hzN)
  have hGroup : carrierSubgroup (B).surface hc l D.region z hzD =
      carrierSubgroup (B).surface hc l N.support z hzN := by
    unfold carrierSubgroup
    rw [carrierDeckGroup_eq_spine_of_fixed_homeomorph (B).surface hc l N D D.region
      (Homeomorph.refl D.region) (fun _ _ => rfl) z hzN hzD]
  have hSub : carrierSubgroup (B).surface hc l D.region z hzD ≤ pieceGroup l.group F z := by
    rw [hGroup]
    exact moving_edge_old_waist_spine_monodromy_le_refined_root
      A T AC Cuts o X κ hκ l p τ hτ hg ι hRead R leaf hleaf z hzF N.support hzN hN
  have hEuler := actual_refined_root_negativeEuler_add_one_le_matrix_generators B hc l N D CY z hzD hC hzN r hr
    (hGroup.symm ▸ hNon) F hzF HS HD hSub
    (fun d hd => Finset.mem_map.mpr ⟨d,hJ hd,rfl⟩)
  rwa [native_refined_root_negativeEuler_eq_actual_complexity A T AC Cuts p X τ hτ l z hzF v hV]
    at hEuler

include hκ in
/-- The retained old waist and arc may lie on the frontier of the actual
augmented physical root. Its true ordered cut vertex has bounded surface
complexity from the exact core and ambient area comparison. -/
theorem moving_edge_actual_refined_root_complexity_add_one_le_edges
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (R : (T.cut p).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (N : EmbeddedNetwork.{u,0} (B).surface.Point) [PreconnectedSpace N.support]
    (D : NeighborhoodData N) (hC : SpineCollars D) (z : ℍ)
    (hzN : (B).surface.project z ∈ N.support) (hzF : z ∈ cutOpen l.group F)
    (hNon : ¬IsCyclic (carrierSubgroup (B).surface hc l N.support z hzN))
    (hN : N.support ⊆ sourceImage B hc l F z ∪
      ⋃ i : Fin k, (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (hJ : essentialGeodesics B N D CY hc (sourceLoopStraightening (B) hc l) ⊆ F₀)
    (v : Fin (T.cut p).components)
    (hV : sourceImage B hc l F z = (Q v).point '' intrinsicInterior (Q v).model) :
    WP.complexity ((T.cut p).genus v) ((T.cut p).boundaryCount v) + 1 ≤ Nat.card N.Edge := by
  let hzD : (B).surface.project z ∈ D.region := interior_subset (D.support_interior hzN)
  obtain ⟨r,hr,hCard⟩ := carrierSubgroup_generators_of_fixed_homeomorph (B).surface hc l N D D.region
    (Homeomorph.refl D.region) (fun _ _ => rfl) z hzN hzD
  exact (moving_edge_actual_refined_root_complexity_add_one_le_generators A T AC Cuts o p X κ hκ τ hτ l
    hg ι hRead R leaf hleaf N D hC z hzN hzF hNon hN hJ v hV r hr).trans hCard

include hκ in
/-- A true non-loop edge is omitted in the Euler bound of the SAME actual
augmented cut. The original three-edge spines therefore give complexity
at most one. -/
theorem moving_edge_actual_refined_root_complexity_add_two_le_edges_of_nonloop
    (hg : 1 ≤ g) (ι : Fin k ↪ Fin m) (hRead : ∀ i, τ (ι i) = κ i)
    (R : (T.cut p).Gluing ι (T.cut o))
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (N : EmbeddedNetwork.{u,0} (B).surface.Point) [PreconnectedSpace N.support]
    (D : NeighborhoodData N) (hC : SpineCollars D) (z : ℍ)
    (hzN : (B).surface.project z ∈ N.support) (hzF : z ∈ cutOpen l.group F)
    (hNon : ¬IsCyclic (carrierSubgroup (B).surface hc l N.support z hzN))
    (hN : N.support ⊆ sourceImage B hc l F z ∪
      ⋃ i : Fin k, (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (hJ : essentialGeodesics B N D CY hc (sourceLoopStraightening (B) hc l) ⊆ F₀)
    (v : Fin (T.cut p).components)
    (hV : sourceImage B hc l F z = (Q v).point '' intrinsicInterior (Q v).model)
    (e : N.Edge) (he : N.curve e (N.start e) ≠ N.curve e (N.finish e)) :
    WP.complexity ((T.cut p).genus v) ((T.cut p).boundaryCount v) + 2 ≤ Nat.card N.Edge := by
  let hzD : (B).surface.project z ∈ D.region := interior_subset (D.support_interior hzN)
  obtain ⟨r,hr,hCard⟩ := carrierSubgroup_generators_omit_nonloop (B).surface hc l N D z hzN hzD e he
  have hEuler := moving_edge_actual_refined_root_complexity_add_one_le_generators A T AC Cuts o p X κ hκ τ hτ l
    hg ι hRead R leaf hleaf N D hC z hzN hzF hNon hN hJ v hV r hr
  omega

end WP.V5.Stage1.LeafNeighborhood
