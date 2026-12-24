import Papers.WP.Proof.Local.TwoRootLeadingWeighted.WeightedSum
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Complete
import Papers.WP.Proof.External.SourceIdentifiedIntrinsicFibre

/-! Actual all-repetition AH roots in the true weighted S2 rebase.
The scalar is the original undivided AH WP integral, not a tuple fibre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators Topology ENNReal
namespace WP.V5.OrbitalLeadingPair
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof
open WP.V5.Stage1.TwoRootWeighted WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Stage1.NonsimpleFunctional WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- The actual undivided root integral divided only by its source P power. -/
theorem actual_raw_normalization (a k:ℕ)(st:Stable 0 (a+k))
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T:ℝ):
 rawFibre M a k st L f T/(2*Real.pi^2)^dimension 0 (a+k)=
 normalizedFibre M a k st L f T:=by
 have hd:((a+k-3:ℕ):ℤ)=(a:ℤ)+(k:ℤ)-3:=by
  have hs:3≤a+k:=by unfold Stable at st;omega
  omega
 simp only [dimension,Nat.mul_zero,Nat.zero_add]
 rw [normalizedFibre,←hd,zpow_neg,zpow_natCast,div_eq_mul_inv,mul_comm]

/-- Zero-mass compatibility is proved for the same original WP measure. -/
theorem actual_raw_zero_volume (a k:ℕ)(st:Stable 0 (a+k))
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T:ℝ)
 (hv:wpVolume G 0 (a+k) (carrierBoundaryLengths a L)=0):
 rawFibre M a k st L f T=0:=by
 rw [rawFibre_eq_volume_mul_average,hv,zero_mul]

theorem actual_raw_nonneg (a k:ℕ)(st:Stable 0 (a+k))
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T:ℝ)(hf:∀t,0≤f t):
 0≤rawFibre M a k st L f T:=by
 unfold rawFibre
 split_ifs with hx
 · apply integral_nonneg
   intro X
   unfold huangFillingOrbital
   apply Finset.sum_nonneg
   intro gamma _
   apply Finset.sum_nonneg
   intro nu _
   have hl:0≤(M.realize 0 a k st L hx X).model.curves.length gamma:=
    ((M.realize 0 a k st L hx X).model.curves.representative gamma).period_pos.le
   exact div_nonneg (mul_nonneg hl (hf _))
    (Real.sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg nu) hl) (by norm_num)))
 · exact le_refl 0

def actualAttachment {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))
 (lam:ℝ)(f:ℝ→ℝ)(T:ℝ)(L:PositiveLengths k)(i:Fin k):ℝ:=
 attachmentDensity P G lam a L i (rawFibre M a k st L.val f T)

theorem actualAttachment_eq {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))
 (lam:ℝ)(f:ℝ→ℝ)(T:ℝ)(L:PositiveLengths k)(i:Fin k):
 actualAttachment M a st lam f T L i=
 normalizedFibre M a k st L.val f T*attachmentCoefficient P G lam a L i:=by
 rw [actualAttachment,attachmentDensity,actual_raw_normalization]

theorem measurable_attachmentCoefficient {k:ℕ}(a:ℕ)(lam:ℝ)(hlam:0<lam)(i:Fin k):
 Measurable (fun L:PositiveLengths k=>attachmentCoefficient P G lam a L i):=by
 have hY:densityY lam∈Icc (0:ℝ) y₀:=
  ⟨(WP.Analysis.densityY_spec lam hlam.le).1.1,(WP.Analysis.densityY_spec lam hlam.le).1.2.le⟩
 have hb:Continuous (fun t:ℝ=>boundaryFactor (densityY lam) t):=by
  simpa only [Function.comp_def,id] using boundaryFactor_joint_continuous.comp
   ((continuous_const:Continuous (fun _:ℝ=>(⟨densityY lam,hY⟩:Icc (0:ℝ) y₀))).prodMk continuous_id)
 have hc(s:Fin k):Measurable (fun L:PositiveLengths k=>
  (planarCapSeries P G (L.val s) (XR (densityY lam))).re):=by
  have hs:Measurable (fun L:PositiveLengths k=>L.val s):=
   (measurable_pi_apply s).comp measurable_subtype_coe
  have hm:=(cap_clipped_measurable P G _
   ⟨(density_saddle_mem lam hlam).1.le,(density_saddle_mem lam hlam).2⟩).comp
    hs
  have he:(fun L:PositiveLengths k=>(planarCapSeries P G (max (L.val s) 0) (XR (densityY lam))).re)=
    (fun L:PositiveLengths k=>(planarCapSeries P G (L.val s) (XR (densityY lam))).re):=by
   funext L
   rw [max_eq_left (L.property s).le]
  change Measurable (fun L:PositiveLengths k=>
   (planarCapSeries P G (max (L.val s) 0) (XR (densityY lam))).re) at hm
  rw [he] at hm
  exact hm
 unfold attachmentCoefficient
 exact (measurable_const.mul (hb.measurable.comp
  ((measurable_pi_apply i).comp measurable_subtype_coe))).mul
   (Finset.measurable_fun_prod _ (fun s _=>hc s))

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
theorem actualAttachment_measurable {k:ℕ}(a:ℕ)(st:Stable 0 (a+k))(hk:1≤k)
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(i:Fin k):
 Measurable (fun L:PositiveLengths k=>actualAttachment M a st lam f T L i):=by
 simp_rw [actualAttachment_eq]
 exact ((normalizedFibre_measurable M
  (Classical.intrinsic_fibre_source W0 Slices M N) a k st hk f T B hf).comp
   measurable_subtype_coe).mul (measurable_attachmentCoefficient a lam hlam i)

include W0 Slices N in
/-- The exact original actual AH integrals instantiate the variable-weight
leading injection. No signed monotonicity or extra factor two is used. -/
theorem actual_ah_leading_integrals_le {k1 k2:ℕ}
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
   (fun L=>rawFibre M a1 k2 st1 L.val f T))≤
 (∑i:Fin k1,∫⁻L:PositiveLengths k1,
   ENNReal.ofReal (actualAttachment M a0 st0 lam f T L i)*∏s,ENNReal.ofReal (L.val s)
   ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
 (∑i:Fin k2,∫⁻L:PositiveLengths k2,
   ENNReal.ofReal (actualAttachment M a1 st1 lam f T L i)*∏s,ENNReal.ofReal (L.val s)
   ∂positiveLengthMeasure.restrict (physicalBox k2 W)):=by
 exact actual_leading_candidate_integrals_le d a0 a1 hd0 hd1 st0 st1 lam hlam W
  (fun L=>rawFibre M a0 k1 st0 L.val f T) (fun L=>rawFibre M a1 k2 st1 L.val f T)
  (fun L=>actual_raw_zero_volume M a0 k1 st0 L.val f T)
  (fun L=>actual_raw_zero_volume M a1 k2 st1 L.val f T)
  (fun i=>(ENNReal.measurable_ofReal.comp
   (actualAttachment_measurable M W0 Slices N a0 st0 hk0 lam hlam f T B hf i)))
  (fun i=>(ENNReal.measurable_ofReal.comp
   (actualAttachment_measurable M W0 Slices N a1 st1 hk1 lam hlam f T B hf i)))

end WP.V5.OrbitalLeadingPair
