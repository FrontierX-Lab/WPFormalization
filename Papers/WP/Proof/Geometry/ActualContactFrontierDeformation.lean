import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary
import Mathlib.Topology.CompactOpen

/-! Length comparison for the actual collared frontier after deforming the
recorded dart paths together. The final paths may have contact or be constant. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal

namespace WP.Critical.ShortConfiguration

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry

universe u v w

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, w} X) (R : NetworkRotation N)

private def deformedBoundaryWalk
    (g : C((NetworkDart N × unitInterval) × unitInterval, X))
    (h : ∀ p q, boundaryWalkRelation N R p q → ∀ s, g (p, s) = g (q, s)) :
    C(BoundaryWalkSpace N R, C(unitInterval, X)) := by
  have hEq (p q) (hpq : boundaryWalkRelation N R p q) : g.curry p = g.curry q := by
    ext s
    exact h p q hpq s
  exact ⟨Quot.lift g.curry hEq, continuous_quot_lift hEq g.curry.continuous⟩

private lemma deformed_cycle_variation_le
    (CY : WP.External.FiniteCyclicIntervalGeometry.Classics) (c : R.BoundaryCycle N)
    (g : C((NetworkDart N × unitInterval) × unitInterval, X))
    (h : ∀ p q, boundaryWalkRelation N R p q → ∀ s, g (p, s) = g (q, s))
    (w : N.Edge → ℝ) (hW : ∀ e, 0 ≤ w e)
    (hdart : ∀ d, eVariationOn (fun t => g ((d, t), 1)) univ ≤ ENNReal.ofReal (w d.1)) :
    let H := deformedBoundaryWalk N R g h
    let b : C(BoundaryWalkSpace N R, X) :=
      ⟨fun q => H q 1, (continuous_eval_const 1).comp H.continuous⟩
    (ClosedLoop.postcompose (cycleClosedLoop N R CY c) b).length ≤
      ENNReal.ofReal (∑ d ∈ R.cycleDarts N c, w d.1) := by
  intro H b
  let m := (R.cycleDarts N c).card
  have hm : 0 < m := cycleDarts_card_pos N R c
  let d (j : Fin m) := (cycleDartEquiv N R c j).val
  let l := cycleClosedLoop N R CY c
  have hlocal (j : Fin m) :
      eVariationOn (b ∘ l.map) (Icc (cyclePartitionNode m hm j.val)
        (cyclePartitionNode m hm (j.val + 1))) ≤ ENNReal.ofReal (w (d j).1) := by
    have hc := eVariationOn.comp_eq_of_monotoneOn (b ∘ l.map) (cyclePartitionSegment m hm j)
      ((cyclePartitionSegment_monotone m hm j).monotoneOn univ)
    rw [image_univ, cyclePartitionSegment_range] at hc
    rw [← hc]
    convert hdart (d j) using 1
    congr 1
    funext t
    change b (l.map (cycleSegmentParameter N R c j t)) = g ((d j, t), 1)
    rw [cycleClosedLoop_segment]
    rfl
  calc
    _ ≤ ∑ j : Fin m, ENNReal.ofReal (w (d j).1) :=
      finite_partition_variation_le (b ∘ l.map) m (cyclePartitionNode m hm)
        (cyclePartitionNode_monotone m hm) (cyclePartitionNode_zero m hm)
        (cyclePartitionNode_last m hm) _ hlocal
    _ = ∑ d ∈ R.cycleDarts N c, ENNReal.ofReal (w d.1) := by
      exact ((cycleDartEquiv N R c).sum_comp
        (fun d => ENNReal.ofReal (w d.val.1))).trans
          (Finset.sum_coe_sort (R.cycleDarts N c)
            (fun d : NetworkDart N => ENNReal.ofReal (w d.1)))
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun d _ => hW d.1)).symm

/-- An endpoint-compatible deformation of the original dart paths gives an
upper bound on the entire actual straightened frontier from the final path
variations. A collapsed final dart contributes zero. -/
theorem essentialGeodesics_length_le_deformed_darts
    (B : BorderedGeometry.{u, v}) (N : EmbeddedNetwork.{u, w} B.surface.Point)
    (D : NeighborhoodData N) (CY : WP.External.FiniteCyclicIntervalGeometry.Classics)
    (hc : B.surface.domain = univ) (L : LoopStraighteningClassics B hc)
    (g : C((NetworkDart N × unitInterval) × unitInterval, B.surface.Point))
    (hStart : ∀ p, g (p, 0) = dartPoint N p)
    (hGluing : ∀ p q, boundaryWalkRelation N D.rotation p q → ∀ s, g (p, s) = g (q, s))
    (w : N.Edge → ℝ) (hW : ∀ e, 0 ≤ w e)
    (hVariation : ∀ d, eVariationOn (fun t => g ((d, t), 1)) univ ≤ ENNReal.ofReal (w d.1)) :
    (∑ b ∈ essentialGeodesics B N D CY hc L, B.curves.length b) ≤ 2 * ∑ e, w e := by
  classical
  let H := deformedBoundaryWalk N D.rotation g hGluing
  let b : C(BoundaryWalkSpace N D.rotation, B.surface.Point) :=
    ⟨fun q => H q 1, (continuous_eval_const 1).comp H.continuous⟩
  let W (j : D.rotation.BoundaryCycle N) := ∑ d ∈ D.rotation.cycleDarts N j, w d.1
  have hW' (j) : 0 ≤ W j := Finset.sum_nonneg fun d _ => hW d.1
  have hInitial (q : BoundaryWalkSpace N D.rotation) : H q 0 = boundaryWalk N D.rotation q := by
    induction q using Quot.ind with | _ p => exact hStart p
  have hHom (j : D.rotation.BoundaryCycle N) :
      (frontierCycle B N D CY j).FreelyHomotopic
        (ClosedLoop.postcompose (cycleClosedLoop N D.rotation CY j) b) := by
    let c := cycleClosedLoop N D.rotation CY j
    apply ClosedLoop.homotopy_trans (frontierCycle_homotopic_walk B N D CY j)
    refine ⟨{
      toFun := fun p => H (c.map p.2) p.1
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := fun _ => rfl
      prop' := ?_ }⟩
    · exact continuous_eval.comp
        ((H.continuous.comp (c.map.continuous.comp continuous_snd)).prodMk continuous_fst)
    · exact fun t => hInitial (c.map t)
    · intro s
      exact congrArg (fun t => H t s) c.closed
  have hCompare := straightenedBoundary_length_le_comparison B hc L
    (essentialFrontier B N D CY) (essentialFrontier_simple B N D CY)
    (essentialFrontier_positive B N D CY)
    (fun j => ClosedLoop.postcompose (cycleClosedLoop N D.rotation CY j.val) b)
    (fun j => Or.inl (hHom j.val)) (fun j => W j.val) (fun j => hW' j.val)
    (fun j => deformed_cycle_variation_le N D.rotation CY j.val g hGluing w hW hVariation)
  apply hCompare.trans
  rw [← D.rotation.sum_boundary_weights N w]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun j => (frontierCycle B N D CY j).PositiveHomotopyLength) W]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hW' j.val)

end WP.Critical.ShortConfiguration
