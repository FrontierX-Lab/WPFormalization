import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Weights

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Topology
universe u v w
namespace WP.V5.Stage1.OrbitalEndpoint
open WP WP.External WP.V5.Spectral Set Filter MeasureTheory
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B0 : WP.V5.Local.Joint.SourceBundle A hc}
  {W0 : WP.V5.Local.WPSource.ClassicalWPSource B0}
  {Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0}
  {N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M}
  (hreg : NonsimpleFunctional.ClassicalIntrinsicFibreTarget W0 Slices M N)
include hreg

/-- The critical physical length integral is genuinely integrable, not a
Bochner-default value assigned to a divergent expression. -/
theorem critical_weighted_integrable (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Integrable (fun L : Fin k→ℝ=>NonsimpleFunctional.normalizedFibre M a k hs L f T*
      criticalCapWeight P G L) volume := by
  obtain ⟨C,_hC,hcap⟩:=criticalCapWeight_box_bound P G k (2*T)
  have hdom := (NonsimpleFunctional.normalizedFibre_integrable M hreg a k hs hk f T B hf).abs.const_mul C
  apply hdom.mono'
    ((NonsimpleFunctional.normalizedFibre_measurable M hreg a k hs hk f T B hf).mul
      (criticalCapWeight_measurable P G k)).aestronglyMeasurable
  apply Eventually.of_forall
  intro L
  simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  by_cases hLb : L∈Icc (fun _=>0) (fun _=>2*T)
  · simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hcap L hLb)
      (abs_nonneg (NonsimpleFunctional.normalizedFibre M a k hs L f T))
  · rw [NonsimpleFunctional.normalizedFibre,
      NonsimpleFunctional.rawFibre_zero_off_box M hreg a k hs hk f T B hf L hLb,
      mul_zero,abs_zero,zero_mul,mul_zero]

/-- DCT on the SAME physical I_H, with one actual bound before density. -/
theorem outerIntegral_tendsto_critical (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Tendsto (fun lam : ℝ=>∫L : Fin k→ℝ,
      NonsimpleFunctional.normalizedFibre M a k hs L f T*NonsimpleFunctional.capWeight P G lam L)
      atTop (𝓝 (∫L : Fin k→ℝ,
        NonsimpleFunctional.normalizedFibre M a k hs L f T*criticalCapWeight P G L)) := by
  obtain ⟨C,_hC,hcap⟩:=NonsimpleFunctional.capWeight_box_bound P G k (2*T)
  have hdom := (NonsimpleFunctional.normalizedFibre_integrable M hreg a k hs hk f T B hf).abs.const_mul C
  apply tendsto_integral_filter_of_dominated_convergence
    (fun L : Fin k→ℝ=>C*|NonsimpleFunctional.normalizedFibre M a k hs L f T|)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact ((NonsimpleFunctional.normalizedFibre_measurable M hreg a k hs hk f T B hf).mul
      (NonsimpleFunctional.capWeight_measurable P G lam hlam k)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    apply Eventually.of_forall
    intro L
    simp only [Real.norm_eq_abs,abs_mul]
    by_cases hLb : L∈Icc (fun _=>0) (fun _=>2*T)
    · simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hcap lam hlam L hLb)
        (abs_nonneg (NonsimpleFunctional.normalizedFibre M a k hs L f T))
    · rw [NonsimpleFunctional.normalizedFibre,
        NonsimpleFunctional.rawFibre_zero_off_box M hreg a k hs hk f T B hf L hLb,
        mul_zero,abs_zero,zero_mul,mul_zero]
  · exact hdom
  · exact Eventually.of_forall (fun L=>tendsto_const_nhds.mul (capWeight_tendsto_critical P G L))

/-- Source integer exponent a-1 is retained, including the a=0 inverse x. -/
theorem typeFunctional_div_tendsto (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Tendsto (fun lam : ℝ=>NonsimpleFunctional.typeFunctional M a k hs lam f T/lam)
      atTop (𝓝 (criticalTypeFunctional M a k hs f T)) := by
  have hx:=parent_tendsto_closed.mono_right nhdsWithin_le_nhds
  have hp := (hx.zpow₀ ((a : ℤ)-1) (Or.inl WP.Analysis.xCritical_pos_parameter.ne')).div_const
    ((a.factorial : ℝ)*(k.factorial : ℝ)*(2*Real.pi^2)^k)
  have hh:=hp.mul (outerIntegral_tendsto_critical M hreg a k hs hk f T B hf)
  unfold criticalTypeFunctional
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  unfold NonsimpleFunctional.typeFunctional
  symm
  calc
    _ = (lam/lam)*((XR (densityY lam))^((a : ℤ)-1)/
      ((a.factorial : ℝ)*(k.factorial : ℝ)*(2*Real.pi^2)^k)*
      (∫L : Fin k→ℝ,NonsimpleFunctional.normalizedFibre M a k hs L f T*
        NonsimpleFunctional.capWeight P G lam L)) := by ring
    _ = _ := by rw [div_self hlam.ne',one_mul]

lemma criticalTypeFunctional_zero_complexity (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (hlarge : 2*T/Real.pi<(carrierComplexity 0 a k : ℝ)) :
    criticalTypeFunctional M a k hs f T=0 := by
  have hz:=(NonsimpleFunctional.rawFibre_support M hreg a k hs hk f T B hf).2 hlarge
  unfold criticalTypeFunctional
  have hi : (∫L : Fin k→ℝ,NonsimpleFunctional.normalizedFibre M a k hs L f T*criticalCapWeight P G L)=0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall (fun L=>by
      simp only [NonsimpleFunctional.normalizedFibre,hz,mul_zero,zero_mul,Pi.zero_apply])
  rw [hi,mul_zero]

lemma criticalTypeContribution_zero_off_finite (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (q : ℕ×ℕ) (hq : q∉NonsimpleFunctional.finiteTypeSet T) :
    criticalTypeContribution M q f T=0 := by
  unfold criticalTypeContribution
  split_ifs with h
  · have hn : ¬(q.1<⌊2*T/Real.pi⌋₊+3 ∧ q.2<⌊2*T/Real.pi⌋₊+3) := by
      intro hh
      exact hq (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh.1,Finset.mem_range.mpr hh.2⟩)
    have hm : ⌊2*T/Real.pi⌋₊+1≤carrierComplexity 0 q.1 q.2 := by
      unfold carrierComplexity
      omega
    have hmr : (⌊2*T/Real.pi⌋₊ : ℝ)+1≤(carrierComplexity 0 q.1 q.2 : ℝ) := by exact_mod_cast hm
    exact criticalTypeFunctional_zero_complexity M hreg q.1 q.2 h.1 h.2 f T B hf
      ((Nat.lt_floor_add_one (2*T/Real.pi)).trans_le hmr)
  · rfl

lemma criticalNonsimple_eq_finite (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    criticalNonsimpleFunctional M f T=
      ∑q∈NonsimpleFunctional.finiteTypeSet T,criticalTypeContribution M q f T := by
  unfold criticalNonsimpleFunctional
  exact tsum_eq_sum (fun q hq=>criticalTypeContribution_zero_off_finite M hreg f T B hf q hq)

theorem criticalNonsimple_hasSum (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    HasSum (fun q : ℕ×ℕ=>criticalTypeContribution M q f T) (criticalNonsimpleFunctional M f T) := by
  rw [criticalNonsimple_eq_finite M hreg f T B hf]
  exact hasSum_sum_of_ne_finset_zero (fun q hq=>criticalTypeContribution_zero_off_finite M hreg f T B hf q hq)

theorem typeContribution_div_tendsto (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (q : ℕ×ℕ) :
    Tendsto (fun lam : ℝ=>NonsimpleFunctional.typeContribution M q lam f T/lam) atTop
      (𝓝 (criticalTypeContribution M q f T)) := by
  unfold NonsimpleFunctional.typeContribution criticalTypeContribution
  split_ifs with h
  · exact typeFunctional_div_tendsto M hreg q.1 q.2 h.1 h.2 f T B hf
  · simp only [zero_div]
    exact tendsto_const_nhds

/-- All stable types are retained; the actual finite support is uniform in
lambda and persists at the critical endpoint. -/
theorem nonsimple_div_tendsto (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Tendsto (fun lam : ℝ=>NonsimpleFunctional.nonsimpleFunctional M lam f T/lam) atTop
      (𝓝 (criticalNonsimpleFunctional M f T)) := by
  have ht:=tendsto_finsetSum (NonsimpleFunctional.finiteTypeSet T)
    (fun q _=>typeContribution_div_tendsto M hreg f T B hf q)
  rw [criticalNonsimple_eq_finite M hreg f T B hf]
  apply ht.congr'
  apply Eventually.of_forall
  intro lam
  dsimp only
  rw [NonsimpleFunctional.nonsimpleFunctional_eq_finite M hreg f T B hf]
  exact (Finset.sum_div _ _ _).symm

end WP.V5.Stage1.OrbitalEndpoint
