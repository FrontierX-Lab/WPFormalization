import Papers.WP.Proof.Local.GlobalPatternAllocation.Weights
import Papers.WP.Proof.Local.RecoveredSignedKernel.Isomorphism

/-! The actual signed WP root kernel through ALL classes and EVERY original
complete Euler genus/cusp allocation. No numeric-volume model replaces I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.GlobalAllocation
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))
 (T:MulticurveTopology.{u,v,w,z} G H){n r k:ℕ}(p:SlotPattern k)(g h0:ℕ)

include hF in
/-- Exact actual WP full-class regrouping to ALL original stable Euler
allocations, with every cusp and physical edge label retained. There is
no source law, class-count formula, or root-fixation assumption. -/
theorem actual_all_class_complete_allocation_sum
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 let _ : ∀o:T.Orbit g n r,Fintype (GlobalAllocatedMatching (T.cut o) p g h0):=
   fun o=>globalAllocatedMatchingFintype (T.cut o) p g h0
 (∑o:T.Orbit g n r,(T.coefficient o).toReal*
   ∑A:GlobalAllocatedMatching (T.cut o) p g h0,
     actualChildSignedFactor F (T.cut o) (T.cut_stable o)
       (A.2.2.vertexEquiv.symm (root p)) x hx R hR j hj f)=
   ∑z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n),
     ∑e:Fin r≃Fin (Fintype.card p.Edge),
       actualChildSignedFactor F (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e)
         (allocated_descriptor_stable p g h0 z e) (root p) x hx R hR j hj f := by
 dsimp only
 let inst(o:T.Orbit g n r):Fintype (GlobalAllocatedMatching (T.cut o) p g h0):=
   globalAllocatedMatchingFintype (T.cut o) p g h0
 let weight(z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n))
   (e:Fin r≃Fin (Fintype.card p.Edge)):ℝ:=
     actualChildSignedFactor F (edgePullback ((skeleton p).cutData z.val.1 z.val.2) e)
       (allocated_descriptor_stable p g h0 z e) (root p) x hx R hR j hj f
 calc
  _=∑o:T.Orbit g n r,(T.coefficient o).toReal*
      ∑A:GlobalAllocatedMatching (T.cut o) p g h0,weight A.1 A.2.1:=by
    apply Finset.sum_congr rfl
    intro o _ho
    congr 1
    apply Finset.sum_congr rfl
    intro A _hA
    have h:=isomorphism_actual_signed_factor W0 S F hF A.2.2 (T.cut_stable o)
      (A.2.2.vertexEquiv.symm (root p)) x hx R hR j hj f
    rw [Equiv.apply_symm_apply] at h
    exact h
  _=_:=all_class_complete_allocation_sum p g h0 T weight

end WP.V5.GlobalAllocation
