import Papers.WP.Proof.Local.SourceRootCuspClasses.Flat
import Papers.WP.Proof.Local.SourceRootTypes.SlotRange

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
namespace WP.V5.RootCuspClass
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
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
 (T:MulticurveTopology.{u,v,w,z} G H){n r k:ℕ}(g h0 a:ℕ)

include hF in
/-- The literal actual-root type filter and ALL source patterns regroup
through full actual cut classes to the ORIGINAL complete cusp/genus fibres.
This is the exact finite class sum needed inside the W.7 outer integral. -/
theorem actual_flat_class_pattern_sum
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (∑o:T.Orbit g n r,(T.coefficient o).toReal*
   ∑c:Fin (T.cut o).components,
     if (T.cut o).genus c=h0 ∧WP.V5.Local.CutSlot.cuspCount (T.cut o) c=a then
       WP.V5.RootType.patternRootValue (T.cut o) c g (T.cut_euler o) (T.cut_stable o) k
         (actualChildSignedFactor F (T.cut o) (T.cut_stable o) c x hx R hR j hj f) else 0)=
 ∑p:SlotPattern k,∑z:RootCuspAssignments p g h0 a (n:=n),∑e:Fin r≃Fin (Fintype.card p.Edge),
   actualChildSignedFactor F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
     (allocated_descriptor_stable p g h0 z.val e) (root p) x hx R hR j hj f := by
 let inst(o:T.Orbit g n r)(p:SlotPattern k):Fintype (TypedMatching (T.cut o) p h0 a):=
   typedMatchingFintype (T.cut o) p g h0 a (T.cut_euler o) (T.cut_stable o)
 let inM(o:T.Orbit g n r)(c:Fin (T.cut o).components)(p:SlotPattern k):Fintype (WP.V5.SlotMatching.NominalMatching (T.cut o) c p):=
   allocationNominalMatchingFintype (T.cut o) c p g (T.cut_euler o) (T.cut_stable o)
 let weight(o:T.Orbit g n r)(c:Fin (T.cut o).components):ℝ:=
   actualChildSignedFactor F (T.cut o) (T.cut_stable o) c x hx R hR j hj f
 have ho(o:T.Orbit g n r):
     (∑c:Fin (T.cut o).components,
       if (T.cut o).genus c=h0 ∧WP.V5.Local.CutSlot.cuspCount (T.cut o) c=a then
         WP.V5.RootType.patternRootValue (T.cut o) c g (T.cut_euler o) (T.cut_stable o) k (weight o c) else 0)=
     ∑p:SlotPattern k,∑A:TypedMatching (T.cut o) p h0 a,weight o A.1:=by
   unfold WP.V5.RootType.patternRootValue
   dsimp only
   calc
    _=∑c:Fin (T.cut o).components,∑p:SlotPattern k,
        if (T.cut o).genus c=h0 ∧WP.V5.Local.CutSlot.cuspCount (T.cut o) c=a then
          ∑_M:WP.V5.SlotMatching.NominalMatching (T.cut o) c p,weight o c else 0:=by
      apply Finset.sum_congr rfl
      intro c _hc
      by_cases h:(T.cut o).genus c=h0 ∧WP.V5.Local.CutSlot.cuspCount (T.cut o) c=a
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h,Finset.sum_const_zero]
    _=∑p:SlotPattern k,∑c:Fin (T.cut o).components,
        if (T.cut o).genus c=h0 ∧WP.V5.Local.CutSlot.cuspCount (T.cut o) c=a then
          ∑_M:WP.V5.SlotMatching.NominalMatching (T.cut o) c p,weight o c else 0:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro p _hp
      exact flat_root_type_matching_sum (T.cut o) p g h0 a (T.cut_euler o) (T.cut_stable o) (weight o)
 calc
  _=∑o:T.Orbit g n r,(T.coefficient o).toReal*
      ∑p:SlotPattern k,∑A:TypedMatching (T.cut o) p h0 a,weight o A.1:=by
    apply Finset.sum_congr rfl
    intro o _ho
    exact congrArg (fun v:ℝ=>(T.coefficient o).toReal*v) (ho o)
  _=∑p:SlotPattern k,∑o:T.Orbit g n r,(T.coefficient o).toReal*
      ∑A:TypedMatching (T.cut o) p h0 a,weight o A.1:=by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  _=_:=by
    apply Finset.sum_congr rfl
    intro p _hp
    exact actual_typed_class_assignment_sum W0 S F hF p g h0 a T x hx R hR j hj f

end WP.V5.RootCuspClass
