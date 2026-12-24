import Papers.WP.Proof.Spectral.Huang.ActualPairLeading.Leading

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
namespace WP.V5.OrbitalLeadingPair
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof
open WP.V5.Stage1.TwoRootWeighted WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Stage1.NonsimpleFunctional WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- The actual perimeter bound removes the integration cutoff on each
planar carrier. The remaining cap integral is exactly its Ω contribution. -/
theorem actual_attachment_mass_eq_type {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 ENNReal.ofReal lam*attachmentMass M a st lam f T (2*T)=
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
 have hbox : MeasurableSet (physicalBox k (2*T)) := by
  have heq : physicalBox k (2*T) = ⋂i:Fin k, {L:PositiveLengths k | L.val i≤2*T} := by
   ext L; simp [physicalBox]
  rw [heq]
  exact MeasurableSet.iInter (fun i=>measurableSet_le
   ((measurable_pi_apply i).comp measurable_subtype_coe) measurable_const)
 have hCut : (∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val)
    ∂positiveLengthMeasure.restrict (physicalBox k (2*T))) =
    ∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val) ∂positiveLengthMeasure := by
  rw [←lintegral_indicator hbox]
  apply lintegral_congr
  intro L
  by_cases hL : L∈physicalBox k (2*T)
  · exact Set.indicator_of_mem hL _
  · rw [Set.indicator_of_notMem hL]
    have hOutside : L.val∉Icc (fun _=>0) (fun _=>2*T) := fun h=>hL h.2
    have hz := rawFibre_zero_off_box M (Classical.intrinsic_fibre_source W0 Slices M N)
      a k st hk f T B hf L.val hOutside
    dsimp only [F,normalizedFibre]
    rw [hz,mul_zero,zero_mul,mul_zero,ENNReal.ofReal_zero]
 calc
  _=ENNReal.ofReal lam*(∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val)
    ∂positiveLengthMeasure.restrict (physicalBox k (2*T))):=by rw [he]
  _=ENNReal.ofReal lam*(∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val) ∂positiveLengthMeasure):=by rw [hCut]
  _=ENNReal.ofReal lam*ENNReal.ofReal (∫L:PositiveLengths k,F L.val ∂positiveLengthMeasure):=by
   rw [ofReal_integral_eq_lintegral_ofReal hsub (Eventually.of_forall hn)]
  _=ENNReal.ofReal (lam*(∫L:Fin k→ℝ,F L)):=by rw [hfull,ENNReal.ofReal_mul hlam.le]
  _=ENNReal.ofReal (typeFunctional M a k st lam f T):=by rw [hprinted]

include W0 Slices N in
/-- The original planar coefficient for two ordered, labelled carriers
factors into the product of their true Weil–Petersson contributions. -/
theorem actual_leading_type_eq_printed_product (a0 k1 a1 k2 : ℕ)
    (st0 : Stable 0 (a0+k1)) (st1 : Stable 0 (a1+k2)) (hk0 : 1≤k1) (hk1 : 1≤k2)
    (lam : ℝ) (hlam : 0<lam) (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (hpos : ∀t, 0≤f t) :
    actualLeadingType M a0 k1 a1 k2 st0 st1 lam f T (2*T) =
      ENNReal.ofReal (typeFunctional M a0 k1 st0 lam f T) *
        ENNReal.ofReal (typeFunctional M a1 k2 st1 lam f T) := by
  have hProduct := actual_leading_candidate_integrals_eq
    (fun x=>selectedCuspArray x a0 a1) a0 a1
    (fun x=>selectedCuspArray_zero x a0 a1) (fun x=>selectedCuspArray_one x a0 a1)
    st0 st1 lam hlam (2*T)
    (fun L=>rawFibre M a0 k1 st0 L.val f T) (fun L=>rawFibre M a1 k2 st1 L.val f T)
    (fun L=>actual_raw_zero_volume M a0 k1 st0 L.val f T)
    (fun L=>actual_raw_zero_volume M a1 k2 st1 L.val f T)
    (fun i=>ENNReal.measurable_ofReal.comp
      (actualAttachment_measurable M W0 Slices N a0 st0 hk0 lam hlam f T B hf i))
    (fun i=>ENNReal.measurable_ofReal.comp
      (actualAttachment_measurable M W0 Slices N a1 st1 hk1 lam hlam f T B hf i))
  unfold actualLeadingType
  rw [hProduct]
  change ENNReal.ofReal lam^2 *
      (attachmentMass M a0 st0 lam f T (2*T) * attachmentMass M a1 st1 lam f T (2*T)) = _
  calc
    _ = (ENNReal.ofReal lam * attachmentMass M a0 st0 lam f T (2*T)) *
          (ENNReal.ofReal lam * attachmentMass M a1 st1 lam f T (2*T)) := by
      rw [pow_two]
      ac_rfl
    _ = _ := by
      rw [actual_attachment_mass_eq_type M W0 Slices N a0 st0 hk0 lam hlam f T B hf hpos,
        actual_attachment_mass_eq_type M W0 Slices N a1 st1 hk1 lam hlam f T B hf hpos]

end WP.V5.OrbitalLeadingPair
