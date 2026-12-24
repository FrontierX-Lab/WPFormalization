import Papers.WP.Proof.Spectral.Huang.ActualPairLeading.Attachments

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

def attachmentMass {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))
 (lam:ℝ)(f:ℝ→ℝ)(T W:ℝ):ℝ≥0∞:=
 ∑i:Fin k,∫⁻L:PositiveLengths k,
  ENNReal.ofReal (actualAttachment M a st lam f T L i)*∏s,ENNReal.ofReal (L.val s)
  ∂positiveLengthMeasure.restrict (physicalBox k W)

theorem attachment_sum_density {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))
 (lam:ℝ)(f:ℝ→ℝ)(T:ℝ)(L:PositiveLengths k):
 (∑i:Fin k,actualAttachment M a st lam f T L i*(∏s,L.val s))=
 ((XR (densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/
  ((a.factorial:ℝ)*(k.factorial:ℝ)))*
 (normalizedFibre M a k st L.val f T*capWeight P G lam L.val):=by
 let C:ℝ:=(XR (densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/
  ((a.factorial:ℝ)*(k.factorial:ℝ))
 calc
  _=(C*normalizedFibre M a k st L.val f T)*
    (∑i:Fin k,boundaryFactor (densityY lam) (L.val i)*
     ∏s∈Finset.univ.erase i,(planarCapSeries P G (L.val s) (XR (densityY lam))).re)*(∏s,L.val s):=by
   rw [Finset.mul_sum,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   rw [actualAttachment_eq,attachmentCoefficient]
   dsimp [C]
   ring
  _=_:=by rw [capWeight_eq_source P G lam L.val L.property];ring

theorem actualAttachment_nonneg {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T:ℝ)(hpos:∀t,0≤f t)
 (L:PositiveLengths k)(i:Fin k):0≤actualAttachment M a st lam f T L i:=by
 unfold actualAttachment attachmentDensity
 exact mul_nonneg
  (div_nonneg (actual_raw_nonneg M a k st L.val f T hpos) (by positivity))
  (attachmentCoefficient_nonneg lam hlam a L i)

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- A true positive-measure bound by the original printed AH type. It is
valid for every physical edge box; it does not insert a source cutoff. -/
theorem actual_attachment_mass_le_type {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t)(W:ℝ):
 ENNReal.ofReal lam*attachmentMass M a st lam f T W≤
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
 have he:attachmentMass M a st lam f T W=
  ∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val)
   ∂positiveLengthMeasure.restrict (physicalBox k W):=by
  let w:Fin k→PositiveLengths k→ℝ≥0∞:=fun i L=>
   ENNReal.ofReal (actualAttachment M a st lam f T L i)*∏s,ENNReal.ofReal (L.val s)
  have hm(i:Fin k):Measurable (w i):=
   (ENNReal.measurable_ofReal.comp
    (actualAttachment_measurable M W0 Slices N a st hk lam hlam f T B hf i)).mul
     (Finset.measurable_prod Finset.univ (fun s _=>ENNReal.measurable_ofReal.comp
      ((measurable_pi_apply s).comp measurable_subtype_coe)))
  change (∑i:Fin k,∫⁻L,w i L ∂positiveLengthMeasure.restrict (physicalBox k W))=_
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
    ∂positiveLengthMeasure.restrict (physicalBox k W)):=by rw [he]
  _≤ENNReal.ofReal lam*(∫⁻L:PositiveLengths k,ENNReal.ofReal (F L.val) ∂positiveLengthMeasure):=
   mul_le_mul le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl) bot_le bot_le
  _=ENNReal.ofReal lam*ENNReal.ofReal (∫L:PositiveLengths k,F L.val ∂positiveLengthMeasure):=by
   rw [ofReal_integral_eq_lintegral_ofReal hsub (Eventually.of_forall hn)]
  _=ENNReal.ofReal (lam*(∫L:Fin k→ℝ,F L)):=by rw [hfull,ENNReal.ofReal_mul hlam.le]
  _=ENNReal.ofReal (typeFunctional M a k st lam f T):=by rw [hprinted]

end WP.V5.OrbitalLeadingPair
