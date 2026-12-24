import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRootCarrier
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.NativeCompletion
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! Closed embedding of the whole intrinsic pruning root into the original
surface, through the proper native cut component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.EndpointCuts

open Set _root_.Topology WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} {o : T.Orbit g n r}
  {f : Fin r → H.Primitive g n X} (ho : T.orbitMem o X f)

set_option maxHeartbeats 1000000 in
-- The proof resolves dependent indices of the native completion and original cut together.
/-- Properness holds for every actual cut piece, even when its two formal
boundary sides project to the same ambient curve. -/
theorem cut_piece_point_isProperMap (c : Fin (T.cut o).components) :
    IsProperMap ((Cuts.cut o X f ho).piece c).point := by
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let l := chosenSourceLift B.surface
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group UpperHalfPlane := source_lift_free B.surface l
  let F₀ := physicalCut A X f
  let HS₀ := physicalCut_simple A T AC o X f ho
  let HD₀ := physicalCut_disjoint A T AC o X f ho
  let F := cutClasses B.surface hc B.curves l F₀
  let HS := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l F₀ HS₀
  let HD := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l F₀ HD₀
  obtain ⟨x, hx, _, ⟨e⟩⟩ :=
    exists_original_component_native_completion A T AC Cuts o X f ho l c
  let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀ x hx
  have hNative : IsProperMap Q.point := by
    dsimp only [Q]
    rw [WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece_point]
    exact (sourceIsometry B.surface hc l).toHomeomorph.isProperMap.comp
      ((FiniteCut.RegionCompletion.ambient_proper l.group F x hx HS HD).comp
        (WP.V5.Stage1.IntrinsicULift.pointEquiv.{u} _).toHomeomorph.isProperMap)
  have hmap : ((Cuts.cut o X f ho).piece c).point = Q.point ∘ e.point.symm := by
    funext p
    have he := e.ambient (e.point.symm p)
    rwa [e.point.apply_symm_apply] at he
  rw [hmap]
  exact hNative.comp e.point.symm.toHomeomorph.isProperMap

/-- With separating cuffs, the proper whole-piece map is an embedding
including its genuine attachment circles. -/
theorem planar_cut_piece_closed_embedding (c : Fin (T.cut o).components)
    (hcuts : ∀ e, ∃ U, (T.cut o).IsSide e U) :
    IsClosedEmbedding ((Cuts.cut o X f ho).piece c).point := by
  have hp := cut_piece_point_isProperMap A T AC Cuts ho c
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hp.continuous
    (planar_cut_piece_closed_carrier_injective A T AC Cuts ho c hcuts).1 hp.isClosedMap

end WP.V5.EndpointCuts
