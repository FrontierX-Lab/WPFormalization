import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Edges
import Papers.WP.Proof.Local.TwoRootKernelUpper.Ranks

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.OrbitalPhysical
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.CutEdgeReindex WP.V5.Stage1.PairEdges WP.V5.OrbitalSlotAverage
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

open WP.V5.AHJointKernel WP.V5.Stage1.PairKernelUpper
include W0 Slices N in
/-- The already-proved generic actual root transport, written at the
ORIGINAL x-coordinate used in the ambient source allocation formula. -/
theorem root_weight_at_reindexed_lengths {n r s:ℕ}(D:MulticurveCutData n s)
    (e:Fin r≃Fin s)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components)(x:PositiveLengths r)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    (edgePullback D e).volumeProduct G x.val*
      rootAverage M (edgePullback D e) (edgePullback_stable D e st) c x f T=
      D.volumeProduct G (positiveLengthEquiv e.symm x).val*
        rootAverage M D st c (positiveLengthEquiv e.symm x) f T:=by
  let y:=positiveLengthEquiv e.symm x
  have hx:positiveLengthEquiv e y=x:=by
    apply Subtype.ext
    funext i
    exact congrArg x.val (e.symm_apply_apply i)
  have he:=edgePullback_root_weight W0 Slices M N D e st c y f T B hf
  change (edgePullback D e).volumeProduct G (positiveLengthEquiv e y).val*
    rootAverage M (edgePullback D e) (edgePullback_stable D e st) c (positiveLengthEquiv e y) f T=_ at he
  rw [hx] at he
  exact he

include W0 Slices N in
/-- Exact cancellation of ALL original physical edge orders and inverse
r!, with the actual AH weight, including mismatched ranks and infinite NN
integrals. The full volume and physical Jacobian occur ONCE. -/
theorem actual_root_edge_rank_sum {n s:ℕ}(D:MulticurveCutData n s)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(c:Fin D.components)
    (b:ℕ)(W:ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    (∑r∈Finset.range (b+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑e:Fin r≃Fin s,∫⁻x:PositiveLengths r,
        ENNReal.ofReal ((edgePullback D e).volumeProduct G x.val*
          rootAverage M (edgePullback D e) (edgePullback_stable D e st) c x f T)*
          ∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))=
      if s≤b then (∫⁻y:PositiveLengths s,
        ENNReal.ofReal (D.volumeProduct G y.val*rootAverage M D st c y f T)*
          ∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox s W)) else 0:=by
  let F(y:PositiveLengths s):ℝ≥0∞:=
    ENNReal.ofReal (D.volumeProduct G y.val*rootAverage M D st c y f T)
  have he(r:ℕ)(e:Fin r≃Fin s):
      (∫⁻x:PositiveLengths r,
        ENNReal.ofReal ((edgePullback D e).volumeProduct G x.val*
          rootAverage M (edgePullback D e) (edgePullback_stable D e st) c x f T)*
          ∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∫⁻x:PositiveLengths r,F (positiveLengthEquiv e.symm x)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W):=by
    apply lintegral_congr_ae
    refine Filter.Eventually.of_forall (fun x=>?_) 
    dsimp only
    exact congrArg (fun z:ℝ=>ENNReal.ofReal z*∏i,ENNReal.ofReal (x.val i))
      (root_weight_at_reindexed_lengths W0 Slices M N D e st c x f T B hf)
  calc
    _ = ∑r∈Finset.range (b+1),(r.factorial:ℝ≥0∞)⁻¹*
        ∑e:Fin r≃Fin s,∫⁻x:PositiveLengths r,F (positiveLengthEquiv e.symm x)*
          ∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      apply Finset.sum_congr rfl
      intro r _hr
      congr 1
      apply Finset.sum_congr rfl
      intro e _he
      exact he r e
    _ = _ :=physical_edge_rank_sum b s W F

include W0 Slices N in
/-- Every complete source pattern has its physical edge rank <=k. Thus
the ORIGINAL r<=q+2 source range counts this actual pattern exactly once. -/
theorem actual_pattern_edge_rank_sum {n k:ℕ}(p:SlotPattern k)
    (gen:Fin (Fintype.card (Vertex p))→ℕ)
    (sigma:Fin n→Fin (Fintype.card (Vertex p)))
    (st:∀c,WP.Stable (((skeleton p).cutData gen sigma).genus c)
      (((skeleton p).cutData gen sigma).boundaryCount c))
    (q:ℕ)(hk:k<q+3)(W:ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    (∑r∈Finset.range (q+3),(r.factorial:ℝ≥0∞)⁻¹*
      ∑e:Fin r≃Fin (Fintype.card p.Edge),∫⁻x:PositiveLengths r,
        ENNReal.ofReal ((edgePullback ((skeleton p).cutData gen sigma) e).volumeProduct G x.val*
          rootAverage M (edgePullback ((skeleton p).cutData gen sigma) e)
            (edgePullback_stable _ e st) (root p) x f T)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∫⁻y:PositiveLengths (Fintype.card p.Edge),
        ENNReal.ofReal (((skeleton p).cutData gen sigma).volumeProduct G y.val*
          rootAverage M ((skeleton p).cutData gen sigma) st (root p) y f T)*
          ∏i,ENNReal.ofReal (y.val i)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W):=by
  have hs:Fintype.card p.Edge≤q+2:=by have he:=p.edge_count;omega
  simpa only [show q+2+1=q+3 by omega,ite_eq_left hs] using
    actual_root_edge_rank_sum W0 Slices M N ((skeleton p).cutData gen sigma) st
      (root p) (q+2) W f T B hf

end WP.V5.OrbitalPhysical
