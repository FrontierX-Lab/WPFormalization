import Papers.WP.Proof.Spectral.Hecke.Scalar.TailInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.WP.Proof.Spectral.Hecke.Scalar.RealPowerMoments
import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeInitialIntegral

/-! The original profile layer-cake equality after (K.27). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.HeckeScalarProof

open Set MeasureTheory Filter WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeTailMomentProof
open scoped ENNReal _root_.Topology

/-- The original retained first-moment integrand equals a truncated Hecke
profile power integral, with the exact subtracted b^p term. -/
theorem actual_edge_tail_weighted_moment (p b : ℝ) (hp : 0<p) (hb : 0<b) (hB : b<1/4) :
    (∫ t in Ioo b (1/4:ℝ), p*t^(p-1)*edgeProfileTailLength t) =
      ∫ y in Icc (0:ℝ) (edgeProfileTailLength b), edgeProfile y^p-b^p := by
  let q : ℝ := 1/4
  let S := Icc (0:ℝ) (edgeProfileTailLength b)
  let T := Ioc b q
  let μ := (volume : Measure ℝ).restrict T
  let ν := (volume : Measure ℝ).restrict S
  let g (t : ℝ) := p*t^(p-1)
  let h (y : ℝ) := edgeProfile (max y 0)
  let f (z : ℝ × ℝ) :=
    ({z : ℝ × ℝ | z.1≤h z.2} : Set (ℝ × ℝ)).indicator (fun z => g z.1) z
  have hq : b<q := hB
  have hS : MeasurableSet S := measurableSet_Icc
  have hT : MeasurableSet T := measurableSet_Ioc
  have hν : IsFiniteMeasure ν := ⟨by
    change ((volume:Measure ℝ).restrict S) univ<⊤
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  let _ := hν
  have hh : Continuous h := edgeProfile_continuousOn.comp_continuous
    (continuous_id.max continuous_const) (fun y => le_max_right y 0)
  have hg : Integrable g μ :=
    ((intervalIntegral.intervalIntegrable_rpow' (r:=p-1) (a:=b) (b:=q)
      (by linarith)).const_mul p).1
  have hF : Integrable f (μ.prod ν) := by
    have hProd := hg.mul_prod (integrable_const (1:ℝ) : Integrable (fun _ => (1:ℝ)) ν)
    simp only [mul_one] at hProd
    exact hProd.indicator (measurableSet_le measurable_fst (hh.measurable.comp measurable_snd))
  obtain ⟨hbS,_,_,hbLevel⟩ := actual_edge_tail_exact b hb hB
  have hOuter₁ (t : ℝ) (ht : t∈Ioo b q) : (∫ y, f (t,y) ∂ν)=g t*edgeProfileTailLength t := by
    have ht₀ : 0<t := hb.trans ht.1
    obtain ⟨htS,_,_,htLevel⟩ := actual_edge_tail_exact t ht₀ ht.2
    have hCut : {y : ℝ | t≤h y} ∩ S = Icc (0:ℝ) (edgeProfileTailLength t) := by
      ext y
      constructor
      · rintro ⟨hy,hys⟩
        change t≤h y at hy
        have he : y ∈ {y : ℝ | 0≤y ∧ t≤edgeProfile y} :=
          ⟨hys.1,by simpa only [h,max_eq_left hys.1] using hy⟩
        rwa [htLevel] at he
      · intro hy
        have hY : y ∈ {y : ℝ | 0≤y ∧ t≤edgeProfile y} := by rwa [htLevel]
        have he : 0≤y ∧ t≤edgeProfile y := hY
        refine ⟨by change t≤h y; simpa only [h,max_eq_left he.1] using he.2,?_⟩
        have hbr : y ∈ {y : ℝ | 0≤y ∧ b≤edgeProfile y} := ⟨he.1,ht.1.le.trans he.2⟩
        rw [hbLevel] at hbr
        exact hbr
    let Y := {y : ℝ | t≤h y}
    have hY : MeasurableSet Y := measurableSet_le measurable_const hh.measurable
    have hEq : (fun y => f (t,y)) = Y.indicator (fun _ => g t) := by
      funext y
      by_cases hy : t≤h y <;> simp [f,Y,hy]
    rw [hEq,integral_indicator hY]
    change (∫ y, g t ∂(volume.restrict S).restrict Y) = _
    rw [Measure.restrict_restrict hY,hCut,integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal htS.le,smul_eq_mul,mul_comm]
  have hOuter₂ (y : ℝ) (hy : y∈S) : (∫ t, f (t,y) ∂μ)=edgeProfile y^p-b^p := by
    have hYL : y ∈ {y : ℝ | 0≤y ∧ b≤edgeProfile y} := by rw [hbLevel]; exact hy
    have hyB : b≤edgeProfile y := hYL.2
    have hyQ : edgeProfile y≤q := (edgeProfile_bounds y hy.1).2
    have hyh : h y=edgeProfile y := by simp only [h,max_eq_left hy.1]
    let K := Iic (edgeProfile y)
    have hEq : (fun t => f (t,y)) = K.indicator g := by
      funext t
      by_cases ht : t≤edgeProfile y <;> simp [f,K,hyh,ht]
    have hCut : K ∩ T=Ioc b (edgeProfile y) := by
      ext t
      exact ⟨fun ⟨ht₁,ht₂⟩ => ⟨ht₂.1,ht₁⟩,fun ⟨ht₁,ht₂⟩ => ⟨ht₂,ht₁,ht₂.trans hyQ⟩⟩
    rw [hEq,integral_indicator measurableSet_Iic]
    change (∫ t, g t ∂(volume.restrict T).restrict K) = _
    rw [Measure.restrict_restrict measurableSet_Iic,hCut,←intervalIntegral.integral_of_le hyB]
    rw [show g=(fun t => p*t^(p-1)) from rfl,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1<p-1)),sub_add_cancel]
    field_simp [hp.ne']
  calc
    _ = ∫ t in Ioo b q, ∫ y, f (t,y) ∂ν := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact (hOuter₁ t ht).symm
    _ = ∫ t, ∫ y, f (t,y) ∂ν ∂μ := integral_Ioc_eq_integral_Ioo.symm
    _ = ∫ y, ∫ t, f (t,y) ∂μ ∂ν := integral_integral_swap hF
    _ = _ := setIntegral_congr_fun hS hOuter₂

/-- For p>1 the original retained main term converges to the full model
power moment as the physical threshold decreases to zero. -/
theorem actual_edge_tail_weighted_moment_tendsto (p : ℝ) (hp : 1<p) :
    Tendsto (fun b => ∫ t in Ioo b (1/4:ℝ), p*t^(p-1)*edgeProfileTailLength t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ y in Ici (0:ℝ), edgeProfile y^p)) := by
  have hp₀ : 0<p := zero_lt_one.trans hp
  let μ := (volume : Measure ℝ).restrict (Ici 0)
  let A (y : ℝ) := edgeProfile y^p
  let F (b y : ℝ) := max (A y-b^p) 0
  have hI : Integrable A μ := actual_edge_profile_rpow_integrable p hp
  have hA₀ (y : ℝ) (hy : y∈Ici (0:ℝ)) : 0≤A y :=
    Real.rpow_nonneg (edgeProfile_bounds y hy).1.le _
  have hAc : ContinuousOn A (Ici (0:ℝ)) := by
    apply ContinuousOn.rpow_const edgeProfile_continuousOn
    exact fun _ _ => Or.inr hp₀.le
  have hC₀ : Tendsto (fun b : ℝ => b^p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousWithinAt (fun b : ℝ => b^p) (Ioi (0:ℝ)) 0 :=
      (Real.continuousAt_rpow_const (x:=0) (q:=p) (Or.inr hp₀.le)).continuousWithinAt
    simpa only [ContinuousWithinAt,Real.zero_rpow hp₀.ne'] using h
  have hD : Tendsto (fun b => ∫ y, F b y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, A y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F:=F) (f:=A) A ?_ ?_ hI ?_
    · exact Eventually.of_forall fun b => by
        have hc : ContinuousOn (F b) (Ici (0:ℝ)) :=
          (hAc.sub (continuousOn_const (c:=b^p))).sup (continuousOn_const (c:=(0:ℝ)))
        exact hc.aestronglyMeasurable measurableSet_Ici
    · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), b∈Ioi 0)] with b hb
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ici] with y hy
      have hBn := Real.rpow_nonneg hb.le p
      have hY := hA₀ y hy
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ hBn) hY
    · filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ici] with y hy
      simpa only [F,sub_zero,max_eq_left (hA₀ y hy)] using
        ((tendsto_const_nhds (x:=A y)).sub hC₀).max (tendsto_const_nhds (x:=(0:ℝ)))
  apply hD.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), b∈Ioi 0),
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with b hb hbQ
  rw [actual_edge_tail_weighted_moment p b hp₀ hb hbQ]
  obtain ⟨_,_,_,hLevel⟩ := actual_edge_tail_exact b hb hbQ
  let S := Icc (0:ℝ) (edgeProfileTailLength b)
  have hF (y : ℝ) (hy : y∈Ici (0:ℝ)) : F b y = S.indicator (fun y => A y-b^p) y := by
    by_cases hyS : y∈S
    · rw [indicator_of_mem hyS]
      have hh : y∈{y : ℝ | 0≤y ∧ b≤edgeProfile y} := by rw [hLevel]; exact hyS
      exact max_eq_left (sub_nonneg.mpr (Real.rpow_le_rpow hb.le hh.2 hp₀.le))
    · rw [indicator_of_notMem hyS]
      have hh : edgeProfile y < b := by
        by_contra! h
        apply hyS
        have h' : y∈{y : ℝ | 0≤y ∧ b≤edgeProfile y} := ⟨hy,h⟩
        rwa [hLevel] at h'
      exact max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow (edgeProfile_bounds y hy).1.le hh.le hp₀.le))
  change (∫ y in Ici (0:ℝ), F b y) = ∫ y in S, (A y-b^p)
  rw [setIntegral_congr_fun measurableSet_Ici hF,integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr Icc_subset_Ici_self]

/-- At power one the same retained main term has the exact logarithm
of the inverse physical threshold, with a bounded remainder. -/
theorem actual_edge_tail_weighted_log_moment :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ),
      |(∫ t in Ioo b (1/4:ℝ), edgeProfileTailLength t)-Real.log (1/b)| ≤ C := by
  obtain ⟨E,hE,hApprox⟩ := actual_edge_initial_integral_bound
  let R := edgeProfileTailLength
  have hB : Tendsto (fun b : ℝ => b) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hOne : Tendsto (fun b : ℝ => b*(1+R b)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h := hB.add actual_edge_tail_inverse_limit
    rw [zero_add] at h
    apply h.congr
    intro b
    change b+b*R b=b*(1+R b)
    ring
  have hLog : Tendsto (fun b : ℝ => |Real.log (b*(1+R b))|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_apply,Real.log_one,abs_zero] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hOne).abs
  have hM := actual_edge_tail_inverse_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  refine ⟨E+3,by linarith,?_⟩
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), 0<b),
    hB.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),hM,
    hLog.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with b hb hbQ hbR hbLog
  have hR : 0≤R b := ENNReal.toReal_nonneg
  have hR' : 0<1+R b := by linarith
  have ht := actual_edge_tail_weighted_moment 1 b one_pos hb hbQ
  norm_num only [sub_self,Real.rpow_zero,mul_one,one_mul,Real.rpow_one] at ht
  rw [ht]
  let S := Icc (0:ℝ) (R b)
  have hP : IntegrableOn edgeProfile S :=
    (edgeProfile_continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc
  let : IsFiniteMeasure ((volume:Measure ℝ).restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  have hI : ∫ y in S, (edgeProfile y-b) = (∫ y in S, edgeProfile y)-b*R b := by
    rw [integral_sub hP (integrable_const b),setIntegral_const,measureReal_def,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal hR,smul_eq_mul,mul_comm (R b)]
  change |(∫ y in S, edgeProfile y-b)-Real.log (1/b)|≤E+3
  rw [hI]
  have hRewrite : (∫ y in S, edgeProfile y)-b*R b-Real.log (1/b) =
      ((∫ y in S, edgeProfile y)-Real.log (1+R b)) + Real.log (b*(1+R b))-b*R b := by
    rw [Real.log_mul hb.ne' hR'.ne',Real.log_div one_ne_zero hb.ne',Real.log_one]
    ring
  rw [hRewrite]
  have hA := hApprox (R b) hR
  have hbR₀ : 0≤b*R b := mul_nonneg hb.le hR
  have hbR' : b*R b<2 := hbR
  calc
    _ ≤ |((∫ y in S, edgeProfile y)-Real.log (1+R b)) + Real.log (b*(1+R b))| + |b*R b| := abs_sub _ _
    _ ≤ |(∫ y in S, edgeProfile y)-Real.log (1+R b)|+|Real.log (b*(1+R b))|+|b*R b| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ E+3 := by
      rw [abs_of_nonneg hbR₀]
      linarith only [hA,hbLog,hbR']

/-- For p>1 the normalized ordered-pair error in (K.27) vanishes as
the actual lower cutoff b=c² tends to zero. -/
theorem actual_edge_lower_pair_error_tendsto (p : ℝ) (hp : 1<p) :
    Tendsto (fun b : ℝ => b*∫ t in Ioo b (1/4:ℝ), t^(p-3))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let T := Ioo (0:ℝ) (1/4)
  let μ := (volume:Measure ℝ).restrict T
  let A (t : ℝ) := t^(p-2)
  let F (b : ℝ) := (Ioi b).indicator (fun t : ℝ => b*t^(p-3))
  have hg : -1<p-2 := by linarith
  have hA : Integrable A μ :=
    (intervalIntegral.intervalIntegrable_rpow' (r:=p-2) (a:=0) (b:=1/4) hg).1.mono_set Ioo_subset_Ioc_self
  have hB : Tendsto (fun b : ℝ => b) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun b => ∫ t, F b t ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun b => ∫ t, F b t ∂μ) (𝓝[>] (0:ℝ))
        (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (F:=F) (f:=fun _=>0) A ?_ ?_ hA ?_
      · exact Eventually.of_forall fun b =>
          ((measurable_const.mul (measurable_id.pow_const (p-3))).indicator
            measurableSet_Ioi).aestronglyMeasurable
      · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), 0<b)] with b hb
        filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (show MeasurableSet T from measurableSet_Ioo)]
          with t ht
        have hT : 0<t := ht.1
        change ‖(Ioi b).indicator (fun t : ℝ => b*t^(p-3)) t‖ ≤ A t
        by_cases hbT : b<t
        · rw [indicator_of_mem (show t∈Ioi b from hbT),Real.norm_of_nonneg
            (mul_nonneg hb.le (Real.rpow_nonneg hT.le _))]
          calc
            _ ≤ t*t^(p-3) := mul_le_mul_of_nonneg_right hbT.le (Real.rpow_nonneg hT.le _)
            _ = A t := by
              dsimp only [A]
              rw [mul_comm,←Real.rpow_add_one hT.ne',show (p-3)+1=p-2 by ring]
        · rw [indicator_of_notMem (show t∉Ioi b from hbT),norm_zero]
          exact Real.rpow_nonneg hT.le _
      · filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (show MeasurableSet T from measurableSet_Ioo)]
          with t ht
        have hT : 0<t := ht.1
        have hQ : Tendsto (fun b : ℝ => b*t^(p-3)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
          simpa only [zero_mul] using hB.mul_const (t^(p-3))
        apply hQ.congr'
        filter_upwards [hB.eventually (gt_mem_nhds hT)] with b hb
        change b*t^(p-3)=(Ioi b).indicator (fun t : ℝ => b*t^(p-3)) t
        rw [indicator_of_mem (show t∈Ioi b from hb)]
    simpa only [integral_zero] using h
  apply hL.congr'
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ b : ℝ in 𝓝[>] (0:ℝ), 0<b)] with b hb
  unfold F
  rw [integral_indicator measurableSet_Ioi]
  change (∫ t, b*t^(p-3) ∂(volume.restrict T).restrict (Ioi b)) = _
  rw [Measure.restrict_restrict measurableSet_Ioi]
  have hS : Ioi b ∩ T = Ioo b (1/4) := by
    ext t
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁,h₂.2⟩,fun h => ⟨h.1,hb.trans h.1,h.2⟩⟩
  rw [hS,integral_const_mul]

/-- At p=1 the original pair term stays bounded after division by c². -/
theorem actual_edge_lower_pair_error_at_one (b : ℝ) (hb : 0<b) (hB : b<1/4) :
    b*(∫ t in Ioo b (1/4:ℝ), t^(-2:ℝ))=1-4*b := by
  have hZero : (0:ℝ) ∉ uIcc b (1/4) := by
    rw [uIcc_of_le hB.le]
    exact fun h => hb.not_ge h.1
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hB.le,
    integral_rpow (Or.inr ⟨by norm_num,hZero⟩)]
  norm_num only [show (-2:ℝ)+1= -1 by norm_num,Real.rpow_neg_one,div_neg,div_one]
  field_simp [hb.ne']
  ring

end WP.V5.Spectral.HeckeScalarProof
