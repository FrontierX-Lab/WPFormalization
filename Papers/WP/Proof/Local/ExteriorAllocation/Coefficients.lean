import Papers.WP.Proof.Local.ExteriorAllocation.Volumes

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
namespace WP.V5.ExteriorSource
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.SourceSlotRealization WP.Critical WP.V5.GlobalAllocation
open WP.V5.Stage1.CutBoundary WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows WP.V5.Spectral
variable {n k:ℕ}(p:SlotPattern k)

variable (gen:Fin (Fintype.card (Vertex p))→ℕ)
 (q:Fin (Fintype.card (Vertex p))→₀ℕ)
 (stq:∀v,WP.Stable (gen v) ((skeleton p).degree v+q v))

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
/-- Every original cusp label map contributes the SAME actual exterior
block product. The exact coefficient is n!/(a! product a_i!), including n=0;
blocks are original unordered slot sets and receive no extra b! divisor. -/
theorem original_cusp_label_sum_blocks
 (hq:q.sum (fun _ m=>m)=n)
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (∑sigma:{s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q},
   actualChildSignedFactor F ((skeleton p).cutData gen sigma.val)
     (label_stable p gen q stq sigma) (root p) x (fun i=>(hx i).le) R hR j hj f)=
 (n.factorial:ℝ)/((q (root p)).factorial*
   (∏b:Block p,((q (outer p b)).factorial:ℝ)))*
 (sourceWPIntegral F (gen (root p)) (q (root p)) k (label_root_stable p gen q stq)
   (p.slotLengths (fun e=>x (edgeLab p e)))
   (fun i=>by rw [source_slot_length p gen (fun i:Fin 0=>Fin.elim0 i)];exact hx _)
   R hR j hj f*
   ∏b:Block p,wpVolume G (gen (outer p b)) (q (outer p b)+b.val.card)
     (carrierBoundaryLengths (q (outer p b))
       (fun i=>p.slotLengths (fun e=>x (edgeLab p e)) ((blockEnum p b i).val)))) := by
 let V:ℝ:=sourceWPIntegral F (gen (root p)) (q (root p)) k (label_root_stable p gen q stq)
   (p.slotLengths (fun e=>x (edgeLab p e)))
   (fun i=>by rw [source_slot_length p gen (fun i:Fin 0=>Fin.elim0 i)];exact hx _)
   R hR j hj f*
   ∏b:Block p,wpVolume G (gen (outer p b)) (q (outer p b)+b.val.card)
     (carrierBoundaryLengths (q (outer p b))
       (fun i=>p.slotLengths (fun e=>x (edgeLab p e)) ((blockEnum p b i).val)))
 have hs(sigma:{s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q}):
   actualChildSignedFactor F ((skeleton p).cutData gen sigma.val)
     (label_stable p gen q stq sigma) (root p) x (fun i=>(hx i).le) R hR j hj f=V:=by
   have h:=actual_histogram_kernel_constant p gen q stq W0 S F hF sigma x hx R hR j hj f
   rw [histogram_exterior_product p gen q stq G sigma x (fun i=>(hx i).le)] at h
   exact h
 have hc:(Fintype.card {s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q}:ℝ)=
     (n.factorial:ℝ)/(∏v:Fin (Fintype.card (Vertex p)),((q v).factorial:ℝ)):=by
   rw [Fintype.card_subtype]
   exact cutCuspLabels_card_real n _ q hq
 have hp:((q (root p)).factorial:ℝ)*
     (∏b:Block p,((q (outer p b)).factorial:ℝ))=
     ∏v:Fin (Fintype.card (Vertex p)),((q v).factorial:ℝ):=by
   rw [←prod_outside_blocks p (fun v=>((q v).factorial:ℝ))]
   exact Finset.mul_prod_erase Finset.univ (fun v=>((q v).factorial:ℝ)) (Finset.mem_univ (root p))
 simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [hc,←hp]

end WP.V5.ExteriorSource
