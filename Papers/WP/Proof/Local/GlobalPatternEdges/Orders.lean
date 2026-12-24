import Papers.WP.Proof.Local.GlobalPatternEdges.Transport

/-! Exact original ordered-edge r! across ALL actual edge counts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.GlobalEdges
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses
open WP.V5.GlobalAllocation WP.V5.PatternKernel WP.V5.GenuineChildCut WP.V5.CutEdgeReindex

theorem edge_bijections_card (r s:ℕ) :
 Fintype.card (Fin r≃Fin s)=if r=s then r.factorial else 0 := by
 by_cases h:r=s
 · subst s
   simp only [Fintype.card_perm,Fintype.card_fin,ite_true]
 · let inst:IsEmpty (Fin r≃Fin s):=⟨fun e=>h (by simpa only [Fintype.card_fin] using Fintype.card_congr e)⟩
   rw [Fintype.card_of_isEmpty,ite_eq_right h]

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
 {n k:ℕ}(p:SlotPattern k)(g h0:ℕ)
 (z:completeAssignments (skeleton p) {root p} (fun _=>h0) (g:=g) (n:=n))
local notation "Q"=>CutSkeleton.cutData (skeleton p) (Prod.fst (Subtype.val z)) (Prod.snd (Subtype.val z))

include hF in
/-- The genuine physical changes, not an assigned symmetry factor, give
the original r! cancellation; impossible edge counts contribute zero. -/
theorem all_edge_order_integrals (r:ℕ)(W R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (r.factorial:ℝ)⁻¹*
   (∑e:Fin r≃Fin (Fintype.card p.Edge),
     ∫x,actualPhysicalKernel F (edgePullback Q e) (root p) (allocated_descriptor_stable p g h0 z e)
       x R hR j hj f ∂(positiveLengthMeasure (r:=r)).restrict (physicalBox r W))=
 if r=Fintype.card p.Edge then
   ∫y,actualPhysicalKernel F Q (root p) (Finset.mem_filter.mp z.property).2
     y R hR j hj f ∂(positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
       (physicalBox (Fintype.card p.Edge) W) else 0 := by
 have he(e:Fin r≃Fin (Fintype.card p.Edge)):=
   (allocated_physical_integral p g h0 z e W0 S F hF W R hR j hj f).2
 simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,edge_bijections_card]
 split_ifs
 · rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero r),one_mul]
 · simp only [Nat.cast_zero,zero_mul,mul_zero]

include hF in
/-- The original finite edge-count range contains exactly the pattern
edge count. All data and WP kernels are retained; no independent r! is lost. -/
theorem all_edge_counts_integral (B:ℕ)(hB:Fintype.card p.Edge≤B)
 (W R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 (∑r:Fin (B+1),(r.val.factorial:ℝ)⁻¹*
   (∑e:Fin r.val≃Fin (Fintype.card p.Edge),
     ∫x,actualPhysicalKernel F (edgePullback Q e) (root p) (allocated_descriptor_stable p g h0 z e)
       x R hR j hj f ∂(positiveLengthMeasure (r:=r.val)).restrict (physicalBox r.val W)))=
   ∫y,actualPhysicalKernel F Q (root p) (Finset.mem_filter.mp z.property).2
     y R hR j hj f ∂(positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
       (physicalBox (Fintype.card p.Edge) W) := by
 simp_rw [all_edge_order_integrals (p:=p) (g:=g) (h0:=h0) (z:=z)
   (W0:=W0) (S:=S) (F:=F) (hF:=hF)]
 let r0:Fin (B+1):=⟨Fintype.card p.Edge,Nat.lt_succ_of_le hB⟩
 rw [Finset.sum_eq_single r0]
 · exact ite_eq_left rfl
 · intro r _hr hne
   exact ite_eq_right (fun h=>hne (Fin.ext h))
 · intro h
   exact False.elim (h (Finset.mem_univ r0))

end WP.V5.GlobalEdges
