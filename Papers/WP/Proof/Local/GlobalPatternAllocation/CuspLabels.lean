import Papers.WP.Proof.Local.RecoveredSignedKernel.RootFactorization
import Papers.WP.Proof.Combinatorics.SkeletonSeries.Sides

/-! The SAME actual signed root-I_f kernel across the original individually
labelled cusp maps. The exact multinomial includes n=0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.GlobalAllocation
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.SourceSlotRealization WP.Critical
open WP.V5.Stage1.CutBoundary WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows
variable {n k:ℕ}(p:SlotPattern k)

/-- Complete root halfsides, with both germs of every self-pair. -/
theorem source_root_degree : (skeleton p).degree (root p)=k := by
 have h:=Fintype.card_congr (labData p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i))
 simp only [Fintype.card_fin] at h
 change k=(skeleton p).degree (root p) at h
 exact h.symm

variable (gen:Fin (Fintype.card (Vertex p))→ℕ)
 (q:Fin (Fintype.card (Vertex p))→₀ℕ)
 (stq:∀v,WP.Stable (gen v) ((skeleton p).degree v+q v))

include stq in
/-- Stable actual children follow from the SAME complete histogram. -/
theorem label_stable (sigma:{s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q}) :
 ∀v,WP.Stable (((skeleton p).cutData gen sigma.val).genus v)
   (((skeleton p).cutData gen sigma.val).boundaryCount v) := by
 intro v
 apply (stable_iff (skeleton p) gen sigma.val v).mpr
 rw [sigma.property]
 exact stq v

include stq in
theorem label_root_stable : WP.Stable (gen (root p)) (q (root p)+k) := by
 have h:=stq (root p)
 rw [source_root_degree,Nat.add_comm] at h
 exact h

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

include hF in
/-- Every actual label map in the SAME histogram has the SAME original
source root I_f and exterior physical WP product. No fibre value is assumed. -/
theorem actual_histogram_kernel_constant
 (sigma:{s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q})
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 actualChildSignedFactor F ((skeleton p).cutData gen sigma.val)
   (label_stable p gen q stq sigma) (root p) x (fun i=>(hx i).le) R hR j hj f=
 sourceWPIntegral F (gen (root p)) (q (root p)) k (label_root_stable p gen q stq)
   (p.slotLengths (fun e=>x (edgeLab p e)))
   (fun i=>by rw [source_slot_length p gen sigma.val];exact hx _) R hR j hj f*
   ∏v∈Finset.univ.erase (root p),wpVolume G (gen v) ((skeleton p).degree v+q v)
     (extendBoundaryLengths ((skeleton p).degree v+q v) (physicalLengths (skeleton p) x v)) := by
 have hroot:cutCuspHistogram sigma.val (root p)=q (root p):=congrArg (fun q=>q (root p)) sigma.property
 rw [nominal_actual_factor_eq_source W0 S F hF p gen sigma.val (label_stable p gen q stq sigma)
   (gen (root p)) (q (root p)) rfl hroot (label_root_stable p gen q stq) x hx R hR j hj f]
 congr 1
 apply Finset.prod_congr rfl
 intro v _hv
 have h:=WP.V5.Stage1.SkeletonSeries.actual_component_volume (skeleton p) P G gen sigma.val x (fun i=>(hx i).le) v
   (label_stable p gen q stq sigma v)
 rw [sigma.property] at h
 exact h

include hF in
/-- Exact ORIGINAL cusp-label multinomial for the actual signed I_f WP
kernel, including n=0, with root a! and every exterior a_i! explicit. -/
theorem actual_original_cusp_label_sum
 (hq:q.sum (fun _ m=>m)=n)
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (∑sigma:{s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q},
   actualChildSignedFactor F ((skeleton p).cutData gen sigma.val)
     (label_stable p gen q stq sigma) (root p) x (fun i=>(hx i).le) R hR j hj f)=
 (n.factorial:ℝ)/((q (root p)).factorial*
   (∏v∈Finset.univ.erase (root p),((q v).factorial:ℝ)))*
 (sourceWPIntegral F (gen (root p)) (q (root p)) k (label_root_stable p gen q stq)
   (p.slotLengths (fun e=>x (edgeLab p e)))
   (fun i=>by rw [source_slot_length p gen (fun i:Fin 0=>Fin.elim0 i)];exact hx _)
   R hR j hj f*
   ∏v∈Finset.univ.erase (root p),wpVolume G (gen v) ((skeleton p).degree v+q v)
     (extendBoundaryLengths ((skeleton p).degree v+q v) (physicalLengths (skeleton p) x v))) := by
 let V:ℝ:=sourceWPIntegral F (gen (root p)) (q (root p)) k (label_root_stable p gen q stq)
   (p.slotLengths (fun e=>x (edgeLab p e)))
   (fun i=>by rw [source_slot_length p gen (fun i:Fin 0=>Fin.elim0 i)];exact hx _)
   R hR j hj f*
   ∏v∈Finset.univ.erase (root p),wpVolume G (gen v) ((skeleton p).degree v+q v)
     (extendBoundaryLengths ((skeleton p).degree v+q v) (physicalLengths (skeleton p) x v))
 have hs(sigma:{s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q}):
   actualChildSignedFactor F ((skeleton p).cutData gen sigma.val)
     (label_stable p gen q stq sigma) (root p) x (fun i=>(hx i).le) R hR j hj f=V:=
   actual_histogram_kernel_constant p gen q stq W0 S F hF sigma x hx R hR j hj f
 have hc:(Fintype.card {s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q}:ℝ)=
     (n.factorial:ℝ)/(∏v:Fin (Fintype.card (Vertex p)),((q v).factorial:ℝ)):=by
   rw [Fintype.card_subtype]
   exact cutCuspLabels_card_real n _ q hq
 have hp:((q (root p)).factorial:ℝ)*
     (∏v∈Finset.univ.erase (root p),((q v).factorial:ℝ))=
     ∏v:Fin (Fintype.card (Vertex p)),((q v).factorial:ℝ):=
   Finset.mul_prod_erase Finset.univ (fun v=>((q v).factorial:ℝ)) (Finset.mem_univ (root p))
 simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [hc,←hp]

end WP.V5.GlobalAllocation
