import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Aggregate
import Papers.WP.Proof.Local.TwoRootSourceLeading.Model
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Error

/-! Exact factorization of the physical planar model into its original one-carrier means. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators _root_.Topology ENNReal
namespace WP.V5.OrbitalLeadingPair
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof
open WP.V5.Stage1.TwoRootWeighted WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Stage1.NonsimpleFunctional WP.Task2.CoefficientsWindows
open WP.V5.RootRegularity
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- The exhaustive candidate integral factorizes into the two original actual AH attachment masses. -/
theorem actual_ah_leading_integrals_eq {k1 k2:ℕ}
 (d:(x:WP.V5.Stage1.TwoRootLeading.LeadingIndex k1 k2)→
  Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex x.1.val)+1)→ℕ)
 (a0 a1:ℕ)
 (hd0:∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 0)=a0)
 (hd1:∀x,d x (WP.V5.Stage1.TwoRootSkeleton.selectedRoots x.1.val 1)=a1)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (lam:ℝ)(hlam:0<lam)(W:ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (∑x:WP.V5.Stage1.TwoRootLeading.LeadingIndex k1 k2,
  actualCandidateIntegral P G x (d x) a0 a1 lam W
   (fun L=>rawFibre M a0 k1 st0 L.val f T)
   (fun L=>rawFibre M a1 k2 st1 L.val f T)) =
 (∑i:Fin k1,∫⁻L:PositiveLengths k1,
   ENNReal.ofReal (actualAttachment M a0 st0 lam f T L i)*∏s,ENNReal.ofReal (L.val s)
   ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
 (∑i:Fin k2,∫⁻L:PositiveLengths k2,
   ENNReal.ofReal (actualAttachment M a1 st1 lam f T L i)*∏s,ENNReal.ofReal (L.val s)
   ∂positiveLengthMeasure.restrict (physicalBox k2 W)):=by
 exact actual_leading_candidate_integrals_eq d a0 a1 hd0 hd1 st0 st1 lam hlam W
  (fun L=>rawFibre M a0 k1 st0 L.val f T) (fun L=>rawFibre M a1 k2 st1 L.val f T)
  (fun L=>actual_raw_zero_volume M a0 k1 st0 L.val f T)
  (fun L=>actual_raw_zero_volume M a1 k2 st1 L.val f T)
  (fun i=>(ENNReal.measurable_ofReal.comp
   (actualAttachment_measurable M W0 Slices N a0 st0 hk0 lam hlam f T B hf i)))
  (fun i=>(ENNReal.measurable_ofReal.comp
   (actualAttachment_measurable M W0 Slices N a1 st1 hk1 lam hlam f T B hf i)))

include W0 Slices N in
/-- The geometric support of the original root fibre removes the physical length restriction. -/
theorem actual_attachment_mass_eq_type_at_window {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t) :
 ENNReal.ofReal lam*attachmentMass M a st lam f T (2*T) =
 ENNReal.ofReal (typeFunctional M a k st lam f T):=by
 let C:ℝ:=(XR (densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/
  ((a.factorial:ℝ)*(k.factorial:ℝ))
 let F:(Fin k→ℝ)→ℝ:=fun L=>C*(normalizedFibre M a k st L f T*capWeight P G lam L)
 have hC:0≤C:=by
  dsimp [C]
  exact div_nonneg (mul_nonneg (zpow_nonneg (density_saddle_mem lam hlam).1.le _)
   (zpow_nonneg (by positivity) _)) (by positivity)
 have hi:Integrable F volume:=
  (weightedFibre_integrable M (Classical.intrinsic_fibre_source W0 Slices M N)
   a k st hk f T B hf lam hlam).const_mul C
 have hsub:Integrable (fun L:PositiveLengths k=>F L.val) positiveLengthMeasure:=
  (integrableOn_iff_comap_subtypeVal (measurableSet_positive_lengths k)).mp hi.integrableOn
 have hn(L:PositiveLengths k):0≤F L.val:=by
  rw [show F L.val=∑i:Fin k,actualAttachment M a st lam f T L i*(∏s,L.val s) from
   (attachment_sum_density M a st lam f T L).symm]
  exact Finset.sum_nonneg (fun i _=>mul_nonneg
   (actualAttachment_nonneg M a st lam hlam f T hpos L i)
   (Finset.prod_nonneg (fun s _=>(L.property s).le)))
 have he:attachmentMass M a st lam f T (2*T)=
  ∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val)
   ∂positiveLengthMeasure.restrict (physicalBox k (2*T)):=by
  let w:Fin k→PositiveLengths k→ℝ≥0∞:=fun i L=>
   ENNReal.ofReal (actualAttachment M a st lam f T L i)*∏s,ENNReal.ofReal (L.val s)
  have hm(i:Fin k):Measurable (w i):=
   (ENNReal.measurable_ofReal.comp
    (actualAttachment_measurable M W0 Slices N a st hk lam hlam f T B hf i)).mul
     (Finset.measurable_prod Finset.univ (fun s _=>ENNReal.measurable_ofReal.comp
      ((measurable_pi_apply s).comp measurable_subtype_coe)))
  change (∑i:Fin k,∫⁻L,w i L ∂positiveLengthMeasure.restrict (physicalBox k (2*T)))=_
  rw [←lintegral_finsetSum Finset.univ (fun i _=>hm i)]
  apply lintegral_congr
  intro L
  dsimp only [w]
  rw [show F L.val=∑i:Fin k,actualAttachment M a st lam f T L i*(∏s,L.val s) from
   (attachment_sum_density M a st lam f T L).symm,
   ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg
    (actualAttachment_nonneg M a st lam hlam f T hpos L i)
    (Finset.prod_nonneg (fun s _=>(L.property s).le)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul' (Finset.prod_nonneg (fun s _=>(L.property s).le)),
   ENNReal.ofReal_prod_of_nonneg (fun s _=>(L.property s).le)]
 have hfull:(∫L:PositiveLengths k,F L.val ∂positiveLengthMeasure)=∫L:Fin k→ℝ,F L:=by
  have hx:=integral_subtype_comap (μ:=volume) (measurableSet_positive_lengths k) F
  refine hx.trans ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro L hL
  dsimp [F]
  rw [normalizedFibre,rawFibre_zero_nonpositive M a k st L f T hL,mul_zero,zero_mul,mul_zero]
 have hprinted:lam*(∫L:Fin k→ℝ,F L)=typeFunctional M a k st lam f T:=by
  rw [show (∫L:Fin k→ℝ,F L)=C*(∫L:Fin k→ℝ,
   normalizedFibre M a k st L f T*capWeight P G lam L) from integral_const_mul _ _]
  unfold typeFunctional
  dsimp [C]
  rw [zpow_neg,zpow_natCast]
  ring
 calc
  _=ENNReal.ofReal lam*(∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val)
    ∂positiveLengthMeasure.restrict (physicalBox k (2*T))):=by rw [he]
  _=ENNReal.ofReal lam*(∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val) ∂positiveLengthMeasure):=by
   congr 1
   rw [← lintegral_indicator (measurableSet_physicalBox _ _)]
   apply lintegral_congr
   intro L
   by_cases hL : L ∈ physicalBox k (2*T)
   · rw [Set.indicator_of_mem hL]
   · rw [Set.indicator_of_notMem hL]
     have hn' : L.val ∉ Icc (fun _ => 0) (fun _ => 2*T) := fun h => hL h.2
     have hz := rawFibre_zero_off_box M (Classical.intrinsic_fibre_source W0 Slices M N)
       a k st hk f T B hf L.val hn'
     simp only [F,normalizedFibre,hz,zero_mul,mul_zero,ENNReal.ofReal_zero]
  _=ENNReal.ofReal lam*ENNReal.ofReal (∫L:PositiveLengths k,F L.val ∂positiveLengthMeasure):=by
   rw [ofReal_integral_eq_lintegral_ofReal hsub (Eventually.of_forall hn)]
  _=ENNReal.ofReal (lam*(∫L:Fin k→ℝ,F L)):=by rw [hfull,ENNReal.ofReal_mul hlam.le]
  _=ENNReal.ofReal (typeFunctional M a k st lam f T):=by rw [hprinted]

end WP.V5.OrbitalLeadingPair

namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- On the original density the clipping of the summed geometric kernel
can be distributed exactly across its nonnegative leading candidates. -/
theorem actual_model_density_eq_candidates {k1 k2:ℕ}
 (p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})
 (a0 a1:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T:ℝ)(y:PositiveLengths (Fintype.card p.val.Edge)):
 actualModelDensity M p a0 a1 st0 st1 lam f T y=
 ∑v:{v:Fin (Fintype.card (Vertex p.val)+1)//v∈leadingCandidates
  (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)},
 ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
 ENNReal.ofReal (rawFibre M a0 k1 st0 (firstSourceLengths p.val y).val f T/
  wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p.val y).val))*
 ENNReal.ofReal (rawFibre M a1 k2 st1 (secondSourceLengths p.val y).val f T/
  wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p.val y).val))*
 ENNReal.ofReal (candidateGeometry P G (⟨p,v⟩:LeadingIndex k1 k2)
  (selectedCuspArray ⟨p,v⟩ a0 a1) lam y)*∏e,ENNReal.ofReal (y.val e):=by
 unfold actualModelDensity
 rw [actual_average_raw_ratio,actual_average_raw_ratio]
 let cs:=leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)
 let cand:Fin (Fintype.card (Vertex p.val)+1)→ℝ:=fun v=>
  fixedAmplitude P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
   (fun _=>0) (fun i=>if i=selectedRoots p.val 0 then a0 else
    if i=selectedRoots p.val 1 then a1 else 0) v lam y.val*
  WP.V5.Stage1.ActualBoundaryGraph.capProductValue P G
   (WP.V5.Stage1.LeadingCompact.capVertices (roots p.val) v).card
   (WP.V5.Stage1.LeadingCompact.capDegrees (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) v)
   (WP.V5.Stage1.LeadingCompact.capLengths (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) v y.val)
   (XR (densityY lam))
 change _*ENNReal.ofReal (∑v∈cs,cand v)*_ = _
 have hnonneg (v : Fin (Fintype.card (Vertex p.val)+1)) (hv : v ∈ cs) :
     0 ≤ cand v := by
   let x : LeadingIndex k1 k2 := ⟨p,⟨v,hv⟩⟩
   exact WP.V5.Stage1.PairSourceLeading.candidateGeometry_nonnegative x
     (selectedCuspArray x a0 a1) a0 a1
     (selectedCuspArray_zero x a0 a1) (selectedCuspArray_one x a0 a1)
     st0 st1 lam hlam y
 rw [ENNReal.ofReal_sum_of_nonneg hnonneg,← Finset.sum_coe_sort cs (fun v => ENNReal.ofReal (cand v))]
 rw [Finset.mul_sum,Finset.sum_mul]
 rfl

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- The full actual model integral equals its complete leading sum with the same cut measure. -/
theorem actual_model_type_eq_leading (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(W:ℝ):
 actualModelType M a0 k1 a1 k2 st0 st1 lam f T W=
 actualLeadingType M a0 k1 a1 k2 st0 st1 lam f T W:=by
 unfold actualModelType actualLeadingType
 congr 1
 rw [Fintype.sum_sigma]
 apply Finset.sum_congr rfl
 intro p _
 calc
  _=∫⁻y:PositiveLengths (Fintype.card p.val.Edge),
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
   lintegral_congr (fun y=>actual_model_density_eq_candidates M p a0 a1 st0 st1 lam hlam f T y)
  _=_:=by
   rw [lintegral_finsetSum Finset.univ (fun v _=>
    measurable_actual_candidate_density M W0 Slices N ⟨p,v⟩ a0 a1 st0 st1 hk0 hk1 lam hlam f T B hf)]
   rfl

include W0 Slices N in
/-- The actual complete planar model on its physical support equals the
product of the two original printed AH type functionals. -/
theorem actual_model_type_eq_printed_product (a0 k1 a1 k2 : ℕ)
    (st0 : Stable 0 (a0+k1)) (st1 : Stable 0 (a1+k2)) (hk0 : 1 ≤ k1) (hk1 : 1 ≤ k2)
    (lam : ℝ) (hlam : 0 < lam) (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (hpos : ∀ t, 0 ≤ f t) :
    actualModelType M a0 k1 a1 k2 st0 st1 lam f T (2*T) =
      ENNReal.ofReal (typeFunctional M a0 k1 st0 lam f T) *
      ENNReal.ofReal (typeFunctional M a1 k2 st1 lam f T) := by
  rw [actual_model_type_eq_leading M W0 Slices N a0 k1 a1 k2 st0 st1 hk0 hk1
    lam hlam f T B hf (2*T)]
  have hm := actual_ah_leading_integrals_eq M W0 Slices N
    (fun x => selectedCuspArray x a0 a1) a0 a1
    (fun x => selectedCuspArray_zero x a0 a1) (fun x => selectedCuspArray_one x a0 a1)
    st0 st1 hk0 hk1 lam hlam (2*T) f T B hf
  unfold actualLeadingType
  rw [hm]
  change ENNReal.ofReal lam^2 *
    (attachmentMass M a0 st0 lam f T (2*T) * attachmentMass M a1 st1 lam f T (2*T)) = _
  calc
    _ = (ENNReal.ofReal lam * attachmentMass M a0 st0 lam f T (2*T)) *
      (ENNReal.ofReal lam * attachmentMass M a1 st1 lam f T (2*T)) := by
        rw [pow_two]
        ac_rfl
    _ = _ := by
      rw [actual_attachment_mass_eq_type_at_window M W0 Slices N a0 st0 hk0 lam hlam f T B hf hpos,
        actual_attachment_mass_eq_type_at_window M W0 Slices N a1 st1 hk1 lam hlam f T B hf hpos]

end WP.V5.OrbitalS2
