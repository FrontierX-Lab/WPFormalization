import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Model

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- The original first block is a Borel coordinate reading, even with
self-pairs or shared seams. Independence is not asserted here. -/
theorem measurable_first_source {k1 k2:ℕ}(p:SlotPattern (k1+k2)):
 Measurable (firstSourceLengths p):=by
 apply Measurable.subtype_mk
 apply Measurable.of_eval
 intro i
 change Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
  p.slotLengths (fun e=>y.val (edgeLab p e)) (Fin.castAdd k2 i))
 simp_rw [WP.V5.SourceSlotRealization.source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)]
 exact (measurable_pi_apply _).comp measurable_subtype_coe

theorem measurable_second_source {k1 k2:ℕ}(p:SlotPattern (k1+k2)):
 Measurable (secondSourceLengths p):=by
 apply Measurable.subtype_mk
 apply Measurable.of_eval
 intro i
 change Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
  p.slotLengths (fun e=>y.val (edgeLab p e)) (Fin.natAdd k1 i))
 simp_rw [WP.V5.SourceSlotRealization.source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)]
 exact (measurable_pi_apply _).comp measurable_subtype_coe

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
theorem measurable_actual_candidate_density {k1 k2:ℕ}(x:LeadingIndex k1 k2)
 (a0 a1:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Measurable (fun y:PositiveLengths (Fintype.card x.1.val.Edge)=>
 ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
 ENNReal.ofReal (rawFibre M a0 k1 st0 (firstSourceLengths x.1.val y).val f T/
  wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val))*
 ENNReal.ofReal (rawFibre M a1 k2 st1 (secondSourceLengths x.1.val y).val f T/
  wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val))*
 ENNReal.ofReal (candidateGeometry P G x (selectedCuspArray x a0 a1) lam y)*
  ∏e,ENNReal.ofReal (y.val e)):=by
 have he:(fun y:PositiveLengths (Fintype.card x.1.val.Edge)=>
   ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
   ENNReal.ofReal (rawFibre M a0 k1 st0 (firstSourceLengths x.1.val y).val f T/
    wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val))*
   ENNReal.ofReal (rawFibre M a1 k2 st1 (secondSourceLengths x.1.val y).val f T/
    wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val))*
   ENNReal.ofReal (candidateGeometry P G x (selectedCuspArray x a0 a1) lam y)*
    ∏e,ENNReal.ofReal (y.val e))=
  (fun y=>ENNReal.ofReal (actualAttachment M a0 st0 lam f T (firstSourceLengths x.1.val y) (encode x).1)*
   ENNReal.ofReal (actualAttachment M a1 st1 lam f T (secondSourceLengths x.1.val y) (encode x).2)*
    ∏e,ENNReal.ofReal (y.val e)):=by
   funext y
   rw [actual_candidate_nn_rebase x (selectedCuspArray x a0 a1) a0 a1
    (selectedCuspArray_zero x a0 a1) (selectedCuspArray_one x a0 a1)
    st0 st1 lam hlam y _ _
    (actual_raw_zero_volume M a0 k1 st0 (firstSourceLengths x.1.val y).val f T)
    (actual_raw_zero_volume M a1 k2 st1 (secondSourceLengths x.1.val y).val f T)]
   rfl
 rw [he]
 exact ((ENNReal.measurable_ofReal.comp
   ((actualAttachment_measurable M W0 Slices N a0 st0 hk0 lam hlam f T B hf _).comp
    (measurable_first_source x.1.val))).mul
   (ENNReal.measurable_ofReal.comp
    ((actualAttachment_measurable M W0 Slices N a1 st1 hk1 lam hlam f T B hf _).comp
     (measurable_second_source x.1.val)))).mul
  (Finset.measurable_prod Finset.univ (fun e _=>ENNReal.measurable_ofReal.comp
   ((measurable_pi_apply e).comp measurable_subtype_coe)))

def actualModelType (a0 k1 a1 k2:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (lam:ℝ)(f:ℝ→ℝ)(T W:ℝ):ℝ≥0∞:=
 ENNReal.ofReal lam^2*∑p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
  ∫⁻y:PositiveLengths (Fintype.card p.val.Edge),actualModelDensity M p a0 a1 st0 st1 lam f T y
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W)

include W0 Slices N in
/-- The FULL actual c2 model is bounded by the genuine weighted leading
sum. This finite pattern/candidate conversion uses no graph cardinal bound. -/
theorem actual_model_type_le_leading (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(W:ℝ):
 actualModelType M a0 k1 a1 k2 st0 st1 lam f T W≤
 actualLeadingType M a0 k1 a1 k2 st0 st1 lam f T W:=by
 unfold actualModelType actualLeadingType
 apply mul_le_mul le_rfl _ bot_le bot_le
 rw [Fintype.sum_sigma]
 apply Finset.sum_le_sum
 intro p _
 calc
  _≤∫⁻y:PositiveLengths (Fintype.card p.val.Edge),
   ∑v:{v:Fin (Fintype.card (Vertex p.val)+1)//v∈leadingCandidates
    (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)},
    ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
    ENNReal.ofReal (rawFibre M a0 k1 st0 (firstSourceLengths p.val y).val f T/
     wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p.val y).val))*
    ENNReal.ofReal (rawFibre M a1 k2 st1 (secondSourceLengths p.val y).val f T/
     wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p.val y).val))*
    ENNReal.ofReal (candidateGeometry P G (⟨p,v⟩:LeadingIndex k1 k2)
     (selectedCuspArray ⟨p,v⟩ a0 a1) lam y)*∏e,ENNReal.ofReal (y.val e)
    ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W):=
   lintegral_mono (fun y=>actual_model_density_le_candidates M p a0 a1 st0 st1 lam f T y)
  _=_:=by
   rw [lintegral_finsetSum Finset.univ (fun v _=>
    measurable_actual_candidate_density M W0 Slices N ⟨p,v⟩ a0 a1 st0 st1 hk0 hk1 lam hlam f T B hf)]
   rfl

include W0 Slices N in
theorem actual_model_type_le_printed_product (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t)(W:ℝ):
 actualModelType M a0 k1 a1 k2 st0 st1 lam f T W≤
 ENNReal.ofReal (typeFunctional M a0 k1 st0 lam f T)*
 ENNReal.ofReal (typeFunctional M a1 k2 st1 lam f T):=
 (actual_model_type_le_leading M W0 Slices N a0 k1 a1 k2 st0 st1 hk0 hk1 lam hlam f T B hf W).trans
 (actual_leading_type_le_product M W0 Slices N a0 k1 a1 k2 st0 st1 hk0 hk1 lam hlam f T B hf hpos W)

end WP.V5.OrbitalS2
