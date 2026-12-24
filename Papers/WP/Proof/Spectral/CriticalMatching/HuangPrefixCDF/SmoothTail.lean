import Papers.WP.Proof.Spectral.CriticalMatching.HuangPrefixCDF.TailBuffer
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.MultiplierMajorant
import Papers.WP.Proof.Spectral.Huang.MeanSource.RealizedMeanComplete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.HuangPrefixCDF
open Set Filter MeasureTheory Metric
open WP.External WP.V5.Spectral WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Spectral.ActualPrefix WP.V5.Spectral.ActualMovingTests
open scoped ENNReal _root_.Topology

lemma actual_multiplier_shape (b:HuangBump) :
    StrictAntiOn (exceptionalMultiplier b) (Iic (1/4)) ∧
    Continuous (exceptionalMultiplier b) ∧
    exceptionalMultiplier b 0=huangMultiplierA b ∧
    ∀t:ℝ,t<1/4 → 1<exceptionalMultiplier b t := by
  obtain ⟨C,hC,hCa⟩:=exceptionalMultiplier_coordinate b
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    change x≤1/4 at hx
    change y≤1/4 at hy
    rw [hC x,hC y]
    apply coordinate_strictMonoOn C
    · change 0≤1/4-y
      linarith [hy]
    · change 0≤1/4-x
      linarith [hx]
    · linarith
  · have heq:exceptionalMultiplier b=(fun t:ℝ=>coordinate C (1/4-t)):=funext hC
    rw [heq]
    exact (coordinate_continuous C).comp (continuous_const.sub continuous_id)
  · rw [hC 0,sub_zero,coordinate_quarter,hCa]
  · intro t ht
    rw [hC t]
    exact coordinate_gt_one C (by linarith)

/-- A right energy buffer keeps a prescribed strict multiplier gap, using
literal actual continuity; no inverse or model-energy identification. -/
lemma actual_multiplier_right_buffer (b:HuangBump)(t r:ℝ)(ht:t<1/4)
    (hr:r<exceptionalMultiplier b t) :
    ∃u:ℝ,t<u ∧ u<1/4 ∧ r<exceptionalMultiplier b u := by
  have hm:Continuous (exceptionalMultiplier b):=(actual_multiplier_shape b).2.1
  let U:Set ℝ:=Iio (1/4)∩{u | r<exceptionalMultiplier b u}
  have hU:IsOpen U:=isOpen_Iio.inter (isOpen_lt continuous_const hm)
  have htU:t∈U:=⟨ht,hr⟩
  obtain ⟨e,he,hball⟩:=Metric.isOpen_iff.mp hU t htU
  let d:ℝ:=min (e/2) ((1/4-t)/2)
  have hd:0<d:=lt_min (by positivity) (by linarith)
  have hde:d<e:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let u:ℝ:=t+d
  have htu:t<u:=by dsimp only [u];linarith
  have huU:u∈U:=by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr htu.le)]
    dsimp only [u]
    linarith
  exact ⟨u,htu,huU.1,huU.2⟩

lemma actual_exceptional_test_integral_le_tail {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    {A:HuangCarrierGeometry G H}{b:HuangBump}(V:ActualExceptionalRealization G H A b)
    (ψ:ℝ→ℝ)(hψ:ExceptionalTest ψ)(hb:∀x,0≤ψ x ∧ ψ x≤1)
    (q:ℝ)(hq:1<q)(hz:∀x:ℝ,x≤q → ψ x=0) :
    (∫x,ψ x ∂V.measureOnReal)≤(V.eta {x:AboveOne | q≤x.val}).toReal := by
  let :IsLocallyFiniteMeasure V.eta:=V.locallyFinite
  have hI0:=(V.weighted (testQuotient ψ) (testQuotient_exceptional ψ hψ)).1
  have hcancel:(fun x:ℝ=>x*testQuotient ψ x)=ψ:=testQuotient_cancel ψ hψ
  have hI:Integrable (fun x:AboveOne=>ψ x.val) V.eta:=
    hI0.congr (Eventually.of_forall fun x=>congrFun hcancel x.val)
  have hpoint(x:AboveOne):ENNReal.ofReal (ψ x.val)≤
      ({x:AboveOne | q≤x.val}).indicator (fun _=>1) x := by
    by_cases hqx:q≤x.val
    · have hmem:x∈{x:AboveOne | q≤x.val}:=hqx
      rw [indicator_of_mem hmem]
      exact ENNReal.ofReal_le_one.mpr (hb _).2
    · rw [hz x.val (le_of_not_ge hqx),ENNReal.ofReal_zero]
      exact bot_le
  have hbound:ENNReal.ofReal (∫x:AboveOne,ψ x.val ∂V.eta)≤V.eta {x:AboveOne | q≤x.val}:=by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>(hb x.val).1)]
    calc
      _ ≤ ∫⁻x:AboveOne,({x:AboveOne | q≤x.val}).indicator (fun _=>1) x ∂V.eta:=
        lintegral_mono hpoint
      _ = _:=by rw [lintegral_indicator_const (measurableSet_le measurable_const measurable_subtype_coe),one_mul]
  have hfinite:V.eta {x:AboveOne | q≤x.val}≠⊤:=
    (aboveOne_tail_lt_top V.eta (huangMultiplierA b) V.supported q hq).ne
  have hreal:=ENNReal.toReal_mono hfinite hbound
  have hnn:0≤∫x:AboveOne,ψ x.val ∂V.eta:=integral_nonneg fun x=>(hb x.val).1
  rw [ENNReal.toReal_ofReal hnn] at hreal
  rw [V.integral_measureOnReal ψ hψ.1.continuous]
  exact hreal

/-- Genuine smooth source tests approach the CLOSED multiplier tail, including
all possible atoms. No diffuse/eta-model identity or desired majorant field. -/
theorem actual_exceptional_prefix_smooth_supply {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    {A:HuangCarrierGeometry G H}{b:HuangBump}(V:ActualExceptionalRealization G H A b)
    (t:ℝ)(ht0:0<t)(ht4:t<1/4)(δ:ℝ)(hδ:0<δ) :
    ∃(u:ℝ)(ψ:ℝ→ℝ),t<u ∧ u<1/4 ∧ ExceptionalTest ψ ∧
      (∀x,0≤ψ x ∧ ψ x≤1) ∧
      (∀ell,0≤ell → ell≤t → ψ (exceptionalMultiplier b ell)=1) ∧
      (∀ell,u<ell → ell<1/4 → ψ (exceptionalMultiplier b ell)=0) ∧
      (∫x,ψ x ∂V.measureOnReal)≤
        (V.eta {x:AboveOne | exceptionalMultiplier b t≤x.val}).toReal+δ := by
  let :IsLocallyFiniteMeasure V.eta:=V.locallyFinite
  let :Measure.Regular V.eta:=V.regular
  obtain ⟨ha,_hcont,_ha0,hpos⟩:=actual_multiplier_shape b
  have hmt:1<exceptionalMultiplier b t:=hpos t ht4
  obtain ⟨q,hq,hqt,hbuf⟩:=aboveOne_tail_outer_buffer V.eta (huangMultiplierA b) V.supported
    (exceptionalMultiplier b t) hmt δ hδ
  obtain ⟨u,htu,hu4,hqu⟩:=actual_multiplier_right_buffer b t q ht4 hqt
  have hum:1<exceptionalMultiplier b u:=hpos u hu4
  have hut:exceptionalMultiplier b u<exceptionalMultiplier b t:=ha ht4.le hu4.le htu
  have htzero:exceptionalMultiplier b t≤exceptionalMultiplier b 0:=
    ha.antitoneOn (by norm_num) ht4.le ht0.le
  obtain ⟨ψ,hψ,hbounds,hone,hzero⟩:=interval_smooth_test
    (exceptionalMultiplier b u) (exceptionalMultiplier b t) (exceptionalMultiplier b 0) hum hut htzero
  refine ⟨u,ψ,htu,hu4,hψ,hbounds,?_,?_,?_⟩
  · intro ell h0 het
    apply hone
    exact ⟨ha.antitoneOn (het.trans ht4.le) ht4.le het,
      ha.antitoneOn (by norm_num) (het.trans ht4.le) h0⟩
  · intro ell hu hell
    exact hzero _ (ha hu4.le hell.le hu).le
  · have hI:=actual_exceptional_test_integral_le_tail V ψ hψ hbounds
      (exceptionalMultiplier b u) hum hzero
    have hfin:V.eta {x:AboveOne | q≤x.val}≠⊤:=
      (aboveOne_tail_lt_top V.eta (huangMultiplierA b) V.supported q hq).ne
    have hmono:(V.eta {x:AboveOne | exceptionalMultiplier b u≤x.val}).toReal≤
        (V.eta {x:AboveOne | q≤x.val}).toReal:=
      ENNReal.toReal_mono hfin (measure_mono (fun _ hx=>hqu.le.trans hx))
    exact hI.trans (hmono.trans hbuf)

end WP.V5.Stage1.HuangPrefixCDF
