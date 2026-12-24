import Papers.WP.Proof.Local.SourceRootCuspClasses.Weights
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
 {n r k:ℕ}(D:MulticurveCutData n r)(p:SlotPattern k)(g h0 a:ℕ)
 (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))

@[instance_reducible] def typedMatchingFintype : Fintype (TypedMatching D p h0 a) :=
 let _:=filteredGlobalMatchingFintype D p g h0 a
 Fintype.ofEquiv (FilteredGlobalMatching D p g h0 a) (typedGlobalEquiv D p g h0 a hEuler st).symm

/-- EVERY actual root of the prescribed original type is retained, and
the full unrooted isomorphism determines that root by its true inverse. -/
theorem typed_root_weight_sum (weight:Fin D.components→ℝ) :
 let _:=typedMatchingFintype D p g h0 a hEuler st
 let _:=filteredGlobalMatchingFintype D p g h0 a
 (∑A:TypedMatching D p h0 a,weight A.1)=
 ∑A:FilteredGlobalMatching D p g h0 a,weight (A.val.2.2.vertexEquiv.symm (root p)) := by
 let _:=typedMatchingFintype D p g h0 a hEuler st
 let _:=filteredGlobalMatchingFintype D p g h0 a
 have h:=Equiv.sum_comp (typedGlobalEquiv D p g h0 a hEuler st)
   (fun A:FilteredGlobalMatching D p g h0 a=>weight (A.val.2.2.vertexEquiv.symm (root p)))
 refine (Finset.sum_congr rfl ?_).trans h
 intro A _hA
 rcases A with ⟨c,⟨M,hg,hc⟩⟩
 change weight c=weight (M.2.2.2.val.vertexEquiv.symm (root p))
 apply congrArg weight
 have hroot:=congrArg M.2.2.2.val.vertexEquiv.symm M.2.2.2.property
 simpa only [Equiv.symm_apply_apply] using hroot

variable (T:MulticurveTopology.{u,v,w,z} G H)

include hF in
/-- SAME actual signed WP factor through the full original genus/cusp
class sum. Both root exchanges and all loop flips are counted before the
full orientation index cancels. No arbitrary root invariance is postulated. -/
theorem actual_typed_class_assignment_sum
 (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 let _ : ∀o:T.Orbit g n r,Fintype (TypedMatching (T.cut o) p h0 a):=
   fun o=>typedMatchingFintype (T.cut o) p g h0 a (T.cut_euler o) (T.cut_stable o)
 (∑o:T.Orbit g n r,(T.coefficient o).toReal*
   ∑A:TypedMatching (T.cut o) p h0 a,
     actualChildSignedFactor F (T.cut o) (T.cut_stable o) A.1 x hx R hR j hj f)=
 ∑z:RootCuspAssignments p g h0 a (n:=n),∑e:Fin r≃Fin (Fintype.card p.Edge),
   actualChildSignedFactor F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
     (allocated_descriptor_stable p g h0 z.val e) (root p) x hx R hR j hj f := by
 dsimp only
 let inst(o:T.Orbit g n r):Fintype (TypedMatching (T.cut o) p h0 a):=
   typedMatchingFintype (T.cut o) p g h0 a (T.cut_euler o) (T.cut_stable o)
 let insF(o:T.Orbit g n r):Fintype (FilteredGlobalMatching (T.cut o) p g h0 a):=
   filteredGlobalMatchingFintype (T.cut o) p g h0 a
 let weight(z:RootCuspAssignments p g h0 a (n:=n))(e:Fin r≃Fin (Fintype.card p.Edge)):ℝ:=
   actualChildSignedFactor F (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
     (allocated_descriptor_stable p g h0 z.val e) (root p) x hx R hR j hj f
 calc
  _=∑o:T.Orbit g n r,(T.coefficient o).toReal*
      ∑A:FilteredGlobalMatching (T.cut o) p g h0 a,weight ⟨A.val.1,A.property⟩ A.val.2.1:=by
    apply Finset.sum_congr rfl
    intro o _ho
    congr 1
    refine (typed_root_weight_sum (T.cut o) p g h0 a (T.cut_euler o) (T.cut_stable o)
      (fun c=>actualChildSignedFactor F (T.cut o) (T.cut_stable o) c x hx R hR j hj f)).trans ?_
    apply Finset.sum_congr rfl
    intro A _hA
    have h:=isomorphism_actual_signed_factor W0 S F hF A.val.2.2 (T.cut_stable o)
      (A.val.2.2.vertexEquiv.symm (root p)) x hx R hR j hj f
    rw [Equiv.apply_symm_apply] at h
    exact h
  _=_:=filtered_class_assignment_sum p g h0 a T weight

end WP.V5.RootCuspClass
