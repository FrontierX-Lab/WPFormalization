import Papers.WP.Proof.Local.GlobalPatternEdges.Absolute
import Papers.WP.Proof.Local.GlobalPatternAllocation.Actual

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
namespace WP.V5.GlobalEdges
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

open WP.V5.GlobalAllocation WP.V5.PatternKernel WP.V5.GenuineChildCut WP.V5.SignedCutIntegral
open WP.V5.CutSupport
open WP.V5.NativeRootBudget WP.V5.Local.CutSlot

/-- The original source law supplies EACH nominal term's absolute
integrability. Root isolation, the actual class realization and actual WP
kernel covariance are proved internally; no case-bound premise survives. -/
theorem exists_actual_family_nominal_outer_integrable :
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup
              (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
      ∀(_T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(_hg:WP.Stable g n),
        (g,n)≠(1,1)→(g,n)≠(2,0)→
        ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j)
          (k:ℕ)(p:SlotPattern k)(h0:ℕ)
          (z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n)),
          2*h0+cutCuspHistogram z.val.2 (root p)+k≤rootCap R j+2→
          Integrable (fun x=>actualPhysicalKernel F ((skeleton p).cutData z.val.1 z.val.2)
            (root p) (Finset.mem_filter.mp z.property).2 x R hR j hj f)
            ((positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
              (WP.V5.CutEdgeReindex.physicalBox (Fintype.card p.Edge)
                (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))) := by
 obtain ⟨F,hRep,hLaw⟩:=exists_actual_source_signed_cut_integrals W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg h11 h20 R hR j hj hLarge f k p h0 z hBudget
 let Q:MulticurveCutData n (Fintype.card p.Edge):=(skeleton p).cutData z.val.1 z.val.2
 let st:∀v,WP.Stable (Q.genus v) (Q.boundaryCount v):=(Finset.mem_filter.mp z.property).2
 have hEuler:(∑v:Fin Q.components,Q.genus v)+Fintype.card p.Edge+1=g+Q.components:=by
   have hz:=(Finset.mem_product.mp (Finset.mem_filter.mp z.property).1).1
   exact ((WP.V5.Stage1.RootedGenus.completeGenusFamily_exact (skeleton p) (skeleton_connected p)
     {root p} (fun _=>h0) g z.val.1).mp hz).2
 obtain ⟨o,⟨J⟩⟩:=T.cut_realizes Q st (skeleton_connected p) hEuler
 have hEdges:Fintype.card p.Edge≤rootCap R j+2:=by
   have he:Fintype.card p.Edge≤k:=by rw [p.edge_count];exact Nat.sub_le _ _
   omega
 let q:CutCase T g n R j:=⟨⟨Fintype.card p.Edge,Nat.lt_succ_of_le hEdges⟩,o⟩
 let c:Fin (T.cut o).components:=J.vertexEquiv (root p)
 let I:(T.cut o).Isomorphism (WP.V5.CutEdgeReindex.edgePullback Q (Equiv.refl _)):=
   {vertexEquiv:=J.vertexEquiv.symm,flip:=J.flip,
    genus_eq:=J.symm.genus_eq,cusp_eq:=J.symm.cusp_eq,edge_eq:=J.symm.edge_eq}
 let M:WP.V5.SlotMatching.NominalMatching (T.cut o) c p:=
   ⟨z.val.1,z.val.2,Equiv.refl _,I,J.vertexEquiv.symm_apply_apply (root p)⟩
 have hroot:legitimateRoot (T.cut o) (rootCap R j) c:=by
   apply (matching_legitimate_iff (T.cut o) c p M (rootCap R j)).mpr
   change 2*z.val.1 (root p)+cutCuspHistogram z.val.2 (root p)+k≤rootCap R j+2
   rw [complete_root_genus p g h0 z]
   exact hBudget
 have hCase:Integrable (caseSigned F T g n R hR j hj f q) (caseMeasure T g n R j q):=
   (hLaw T g n hg h11 h20 R hR j hj hLarge f).1 q
 have hD:=integrable_actual_root_of_case F T g n R hR j hj hLarge q c hroot f hCase
 have he:(fun x:PositiveLengths (Fintype.card p.Edge)=>actualPhysicalKernel F Q (root p) st
     x R hR j hj f)=
   (fun x=>actualPhysicalKernel F (T.cut o) c (T.cut_stable o) x R hR j hj f):=by
   funext x
   have h:=isomorphism_actual_signed_factor W0 S F hRep J st (root p) x.val
     (fun i=>(x.property i).le) R hR j hj f
   exact congrArg (fun v:ℝ=>v*(∏i,x.val i)) h
 have hQ:=hD.congr (Filter.Eventually.of_forall (fun x=>(congrFun he x).symm))
 exact hQ

end WP.V5.GlobalEdges
