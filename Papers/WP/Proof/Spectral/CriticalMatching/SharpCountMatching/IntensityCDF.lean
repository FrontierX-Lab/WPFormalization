import Papers.WP.Proof.Spectral.CriticalMatching.HuangPrefixCDF.SmoothTail
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.FunnelTarget
import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.ActualEnergyContinuity
import Papers.WP.Proof.Critical.PantsEnergy.Intensity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Stage1.SharpCountMatching
open Set MeasureTheory
open WP.External WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.NormalQuadraticWaist WP.V5.Stage1.HuangPrefixCDF
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.FunnelSmoothFamily
open scoped ENNReal _root_.Topology

lemma weighted_positive_subtype_map (f:ℝ→ENNReal) :
    Measure.map (fun s:Waist=>s.val)
      ((volume.comap (fun s:Waist=>s.val)).withDensity (fun s=>f s.val))=
        (volume.restrict (Ioi (0:ℝ))).withDensity f := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA,
    withDensity_apply _ (hA.preimage measurable_subtype_coe),withDensity_apply _ hA,
    Measure.restrict_restrict hA]
  have hsub := setLIntegral_subtype (μ:=(volume:Measure ℝ))
    (s:=Ioi (0:ℝ)) measurableSet_Ioi ((fun s:Waist=>s.val) ⁻¹' A) f
  change (∫⁻s:Waist in (fun s:Waist=>s.val) ⁻¹' A,f s.val
    ∂(volume.comap (fun s:Waist=>s.val)))=_ at hsub
  rw [hsub]
  apply setLIntegral_congr
  exact Filter.Eventually.of_forall fun x=>by
    apply propext
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hx,hpos⟩
      exact ⟨⟨x,hpos⟩,hx,rfl⟩

/-- Exact physical 4pi^2 versus WP 8pi^2 normalization, on the SAME positive
waist measure. No eta, count law or asymptotic is assumed. -/
lemma map_waistIntensity_physical_weight (c:ℝ) :
    Measure.map (fun s:Waist=>s.val) (waistIntensity c)=
      ENNReal.ofReal (c^2/2) • physicalWaistWeightMeasure := by
  unfold waistIntensity
  rw [weighted_positive_subtype_map (fun s:ℝ=>ENNReal.ofReal
    (c^2/(8*Real.pi^2)*Real.sinh (s/2))) ]
  have hf:(fun s:ℝ=>ENNReal.ofReal (c^2/(8*Real.pi^2)*Real.sinh (s/2)))=
      ENNReal.ofReal (c^2/2) • (fun s:ℝ=>ENNReal.ofReal (Real.sinh (s/2)/(4*Real.pi^2))):=by
    funext s
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [←ENNReal.ofReal_mul (by positivity:c^2/2 ≥ 0)]
    congr 1
    field_simp
    ring
  rw [hf,withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rfl

lemma physical_multiplier_tail_eq_energy_sublevel (b:HuangBump)(hE:ModelEnergyRange)
    (t:ℝ)(ht:t<1/4) :
    physicalModelMultiplierMeasure b {x:ℝ | exceptionalMultiplier b t ≤ x}=
      physicalWaistWeightMeasure {s:ℝ | modelEnergy s ≤ t} := by
  have hmeas:Measurable (fun s:ℝ=>exceptionalMultiplier b (modelEnergy s)):=
    (actual_multiplier_shape b).2.1.measurable.comp literal_modelEnergy_continuous.measurable
  unfold physicalModelMultiplierMeasure
  change (Measure.map (fun s:ℝ=>exceptionalMultiplier b (modelEnergy s))
    physicalWaistWeightMeasure) (Ici (exceptionalMultiplier b t))=_
  rw [Measure.map_apply hmeas measurableSet_Ici]
  apply measure_congr
  have hp:∀ᵐs:ℝ ∂physicalWaistWeightMeasure,0 < s:=
    (ae_restrict_mem measurableSet_Ioi).filter_mono
      (withDensity_absolutelyContinuous (volume.restrict (Ioi (0:ℝ))) _).ae_le
  filter_upwards [hp] with s hs
  apply propext
  change exceptionalMultiplier b t ≤ exceptionalMultiplier b (modelEnergy s) ↔ modelEnergy s ≤ t
  exact (actual_multiplier_shape b).1.le_iff_ge ht.le ((hE ⟨s,hs⟩).2.le)

lemma energyIntensity_prefix_physical (c:ℝ)(hE:ModelEnergyRange)(t:ℝ) :
    energyIntensity c hE {e:ActualOperator.LowEnergy | e.val ≤ t}=
      ENNReal.ofReal (c^2/2)*physicalWaistWeightMeasure {s:ℝ | modelEnergy s ≤ t} := by
  have h:=congrArg (fun μ:Measure ℝ=>μ {s:ℝ | modelEnergy s ≤ t})
    (map_waistIntensity_physical_weight c)
  rw [Measure.map_apply measurable_subtype_coe
    (measurableSet_le literal_modelEnergy_continuous.measurable measurable_const),Measure.smul_apply] at h
  rw [energyIntensity,Measure.map_apply (waistToEnergy_continuous hE).measurable
    (measurableSet_le measurable_subtype_coe measurable_const)]
  exact h

/-- Pure OWN closed-CDF consequence of the exact actual eta identity. Atoms
are neither discarded nor silently excluded; the true producer is to be
composed at the final source-facing theorem, not made an external field. -/
theorem actual_eta_closed_prefix_dictionary {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    {A:HuangCarrierGeometry G H}{b:HuangBump}(V:ActualExceptionalRealization G H A b)
    (hEta:V.measureOnReal=physicalModelMultiplierMeasure b)
    (c:ℝ)(hE:ModelEnergyRange)(t:ℝ)(ht:t<1/4) :
    c^2/2*(V.eta {x:AboveOne | exceptionalMultiplier b t ≤ x.val}).toReal=
      (energyIntensity c hE {e:ActualOperator.LowEnergy | e.val ≤ t}).toReal := by
  have htV:V.eta {x:AboveOne | exceptionalMultiplier b t ≤ x.val}=
      physicalModelMultiplierMeasure b {x:ℝ | exceptionalMultiplier b t ≤ x}:=by
    rw [←hEta,ActualExceptionalRealization.measureOnReal]
    change V.eta {x:AboveOne | exceptionalMultiplier b t ≤ x.val}=
      (Measure.map (fun x:AboveOne=>x.val) V.eta) (Ici (exceptionalMultiplier b t))
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Ici]
    rfl
  rw [energyIntensity_prefix_physical c hE t,←physical_multiplier_tail_eq_energy_sublevel b hE t ht,
    ←htV,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:c^2/2 ≥ 0)]

end WP.V5.Stage1.SharpCountMatching
