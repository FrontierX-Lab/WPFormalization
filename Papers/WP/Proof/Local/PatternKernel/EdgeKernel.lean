import Papers.WP.Proof.Local.RecoveredSignedKernel.Isomorphism
import Papers.WP.Proof.Local.CutEdgeReindex.Objects

/-! Actual root-I_f and ALL exterior WP factors under genuine physical
edge-coordinate bijections. The same full boundary labels are transported. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.PatternKernel
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex
open WP.V5.Stage1.CutBoundary WP.V5.BoundaryRelabelProposal.Actual
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   F g n st L hL R hR j hj f
     ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val))
 {n r s:ℕ}(D:MulticurveCutData n r)(e:Fin s≃Fin r)
 (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

include hF in
/-- Complete physical boundary coordinates, not a formal symmetry of
an arbitrary weak WP measure, transport the actual signed root integral. -/
theorem edge_component_signed_integral (c:Fin D.components)
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (∫Y,F ((edgePullback D e).genus c) ((edgePullback D e).boundaryCount c)
   (edgePullback_stable D e st c) ((edgePullback D e).boundaryLengths (x∘e) c)
   (actual_boundary_lengths_nonneg (edgePullback D e) c (x∘e) (fun i=>hx (e i)))
   R hR j hj f Y ∂G.wpMeasure ((edgePullback D e).genus c)
     ((edgePullback D e).boundaryCount c) ((edgePullback D e).boundaryLengths (x∘e) c))=
 (∫Y,F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x c)
   (actual_boundary_lengths_nonneg D c x hx) R hR j hj f Y
   ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)) := by
 exact actual_WP_integral_reindex W0 S F hF (D.genus c)
   ((edgePullback D e).boundaryCount c) (D.boundaryCount c)
   (edgePullback_stable D e st c) (st c)
   ((edgePullback D e).boundaryLengths (x∘e) c)
   (actual_boundary_lengths_nonneg (edgePullback D e) c (x∘e) (fun i=>hx (e i)))
   (D.boundaryLengths x c) (actual_boundary_lengths_nonneg D c x hx)
   (completeBoundaryIndexEquiv D e c).symm (by
     funext i
     have hi:=congrFun (complete_boundary_length_vector D e x c)
       ((completeBoundaryIndexEquiv D e c).symm i)
     simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi.symm)
   R hR j hj f

include st in
/-- The same edge-coordinate map transports every exterior actual WP
volume. This uses the proved volume polynomial dictionary on stable lengths. -/
theorem edge_component_volume (c:Fin D.components)(x:Fin r→ℝ)(hx:∀i,0≤x i) :
 wpVolume G ((edgePullback D e).genus c) ((edgePullback D e).boundaryCount c)
   ((edgePullback D e).boundaryLengths (x∘e) c)=
 wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c) := by
 rw [←complete_boundary_length_vector D e x c]
 exact actual_wp_volume_reindex P G (D.genus c) _ _ (D.boundaryLengths x c)
   (completeBoundaryIndexEquiv D e c) (st c) (actual_boundary_lengths_nonneg D c x hx)

include hF in
/-- Full actual signed root kernel, with all exterior factors and no
volume division, under the physical edge bijection. -/
theorem edge_signed_factor (c:Fin D.components)(x:Fin r→ℝ)(hx:∀i,0≤x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 actualChildSignedFactor F (edgePullback D e) (edgePullback_stable D e st) c
   (x∘e) (fun i=>hx (e i)) R hR j hj f=
 actualChildSignedFactor F D st c x hx R hR j hj f := by
 unfold actualChildSignedFactor
 rw [edge_component_signed_integral W0 S F hF D e st c x hx R hR j hj f]
 congr 1
 exact Finset.prod_congr rfl (fun v _hv=>edge_component_volume D e st v x hx)

end WP.V5.PatternKernel
