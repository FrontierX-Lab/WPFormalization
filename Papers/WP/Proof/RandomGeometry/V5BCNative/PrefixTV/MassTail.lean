import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.SizeAtoms
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-! Bounded source-only replay of already frozen actual tree proofs.
The canonical complete-side-tree source and normalizations are now genuinely
proved. Historical comments calling them ordinary inputs do not describe
the current mathematical closure; no such result is assumed here. -/


/-! Own numerical p-series estimates for the actual sibling m^-3/2 envelope.
There is no independence or distributional input in these inequalities. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.PrefixMassTail

theorem power_three_halves_tail (N : ℕ) (hN : 0 < N) :
    (∑' n : ℕ, ((n+N+1:ℕ):ℝ)^(-((3:ℝ)/2)))≤2*(N:ℝ)^(-((1:ℝ)/2)) := by
  have hNR : (0 : ℝ)<N := by exact_mod_cast hN
  have hanti : AntitoneOn (fun t : ℝ => t^(-((3:ℝ)/2))) (Ici (N:ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hNR.trans_le hx) hxy (by norm_num)
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -((3:ℝ)/2)< -1) hNR
  have h := hanti.tsum_comp_add_le_integral N hi
    (fun t ht => Real.rpow_nonneg (le_of_lt (hNR.trans ht)) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num : -((3:ℝ)/2)< -1) hNR] at h
  convert h using 1
  norm_num
  ring

theorem power_half_partial_sum (N : ℕ) :
    (∑ i∈Finset.range N, ((i+1:ℕ):ℝ)^(-((1:ℝ)/2)))≤2*(N:ℝ)^((1:ℝ)/2) := by
  have hanti : AntitoneOn (fun t : ℝ => t^(-((1:ℝ)/2))) (Ioc (0 : ℝ) (0+(N:ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)
  have hi : IntegrableOn (fun t : ℝ => t^(-((1:ℝ)/2))) (Icc (0 : ℝ) (0+(N:ℝ))) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h := hanti.sum_le_integral_of_integrableOn hi
  rw [integral_rpow (Or.inl (by norm_num : -1< -((1:ℝ)/2)))] at h
  convert h using 1 <;> norm_num
  ring


end WP.V5.Brownian.BC.PrefixMassTail


/-! Own marginal tail estimate. The atom hypothesis will be supplied by the
already proved literal BC per-position law; it asserts no independence. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixMassTail

theorem atom_power_tail_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω→ℕ) (C : ℝ) (hC : 0≤C)
    (hX : ∀ m : ℕ,0 < m → μ {w | X w=m}≤ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))))
    (N : ℕ) (hN : 0 < N) :
    μ {w | N<X w}≤ENNReal.ofReal (2*C*(N:ℝ)^(-((1:ℝ)/2))) := by
  have he : {w | N<X w}=⋃ n : ℕ,{w | X w=n+N+1} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro hw
      exact ⟨X w-(N+1),by omega⟩
    · rintro ⟨n,hn⟩
      omega
  have hs : Summable (fun n : ℕ => ((n+N+1:ℕ):ℝ)^(-((3:ℝ)/2))) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (N+1)).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -((3:ℝ)/2)< -1))
  rw [he]
  calc
    _ ≤ ∑' n : ℕ,μ {w | X w=n+N+1} := measure_iUnion_le _
    _ ≤ ∑' n : ℕ,ENNReal.ofReal (C*((n+N+1:ℕ):ℝ)^(-((3:ℝ)/2))) :=
      ENNReal.tsum_le_tsum (fun n => hX _ (by omega))
    _ = ENNReal.ofReal (C*∑' n : ℕ,((n+N+1:ℕ):ℝ)^(-((3:ℝ)/2))) := by
      rw [←ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hs.mul_left C),tsum_mul_left]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have h := mul_le_mul_of_nonneg_left (power_three_halves_tail N hN) hC
      nlinarith)

end WP.V5.Brownian.BC.PrefixMassTail


/-! Own truncated first moment bound from the exact same marginal atoms. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixMassTail

def truncatedSize (N : ℕ) (X : Ω→ℕ) (w : Ω) : ℝ≥0∞ :=
  if X w≤N then (X w : ℝ≥0∞) else 0

theorem measurable_truncatedSize {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    (X : Ω→ℕ) (hX : Measurable X) : Measurable (truncatedSize N X) := by
  exact Measurable.ite (hX (measurableSet_le measurable_id measurable_const))
    ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp hX) measurable_const

theorem truncatedSize_lintegral_atoms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω→ℕ) (hX : Measurable X) (N : ℕ) :
    (∫⁻ w,truncatedSize N X w ∂μ)=
      ∑ i∈Finset.range N,(i+1 : ℝ≥0∞)*μ {w | X w=i+1} := by
  let f : ℕ→ℝ≥0∞ := (Finset.range (N+1) : Set ℕ).indicator (fun n => (n:ℝ≥0∞))
  have hf : Measurable f := measurable_of_countable _
  have he (w : Ω) : truncatedSize N X w=f (X w) := by
    simp [truncatedSize,f,Set.indicator_apply]
  simp_rw [he]
  rw [←lintegral_map hf hX,lintegral_indicator (Finset.measurableSet _),lintegral_finset,
    Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Measure.map_apply hX (measurableSet_singleton _)]
  simp only [Nat.cast_add,Nat.cast_one]
  rfl

theorem size_power_three_halves (m : ℕ) (hm : 0 < m) :
    (m:ℝ)*(m:ℝ)^(-((3:ℝ)/2))=(m:ℝ)^(-((1:ℝ)/2)) := by
  have hmR : (0 : ℝ)< m := by exact_mod_cast hm
  calc
    _ = (m:ℝ)^(1:ℝ)*(m:ℝ)^(-((3:ℝ)/2)) := by rw [Real.rpow_one]
    _ = (m:ℝ)^(1-((3:ℝ)/2)) := (Real.rpow_add hmR _ _).symm
    _ = _ := by norm_num

theorem atom_power_truncated_moment_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω→ℕ) (hXm : Measurable X) (C : ℝ) (hC : 0≤C)
    (hX : ∀ m : ℕ,0 < m → μ {w | X w=m}≤ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2)))) (N : ℕ) :
    (∫⁻ w,truncatedSize N X w ∂μ)≤ENNReal.ofReal (2*C*(N:ℝ)^((1:ℝ)/2)) := by
  rw [truncatedSize_lintegral_atoms μ X hXm N]
  calc
    _ ≤ ∑ i∈Finset.range N,ENNReal.ofReal (C*((i+1:ℕ):ℝ)^(-((1:ℝ)/2))) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ (i+1 : ℝ≥0∞)*ENNReal.ofReal (C*((i+1:ℕ):ℝ)^(-((3:ℝ)/2))) :=
          mul_le_mul_of_nonneg_left (hX _ (by omega)) (by positivity)
        _ = _ := by
          have hcst : (i+1 : ℝ≥0∞)=ENNReal.ofReal ((i+1:ℕ):ℝ) := by
            calc
              _ = ((i+1:ℕ):ℝ≥0∞) := by simp
              _ = _ := (ENNReal.ofReal_natCast (i+1)).symm
          rw [hcst,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          calc
            _ = C*(((i+1:ℕ):ℝ)*((i+1:ℕ):ℝ)^(-((3:ℝ)/2))) := by push_cast; ring
            _ = _ := congrArg (fun t => C*t) (size_power_three_halves (i+1) (by omega))
    _ = ENNReal.ofReal (C*∑ i∈Finset.range N,((i+1:ℕ):ℝ)^(-((1:ℝ)/2))) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)),Finset.mul_sum]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have h := mul_le_mul_of_nonneg_left (power_half_partial_sum N) hC
      nlinarith)

end WP.V5.Brownian.BC.PrefixMassTail


/-! Own finite-sum truncation and union/Markov bound. No independence is
required. All atom estimates refer to the same underlying measure. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixMassTail

theorem finite_sum_atom_power_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : ℕ) (X : Fin h→Ω→ℕ) (hXm : ∀ i,Measurable (X i)) (C : ℝ) (hC : 0≤C)
    (hX : ∀ i m,0 < m → μ {w | X i w=m}≤ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))))
    (N : ℕ) (hN : 0 < N) (q : ℝ≥0∞) (hq : q≠0) (hqtop : q≠⊤) :
    μ {w | q≤∑ i : Fin h,(X i w : ℝ≥0∞)}≤
      (h:ℝ≥0∞)*ENNReal.ofReal (2*C*(N:ℝ)^(-((1:ℝ)/2)))+
        ((h:ℝ≥0∞)*ENNReal.ofReal (2*C*(N:ℝ)^((1:ℝ)/2)))/q := by
  classical
  let T : Ω→ℝ≥0∞ := fun w => ∑ i : Fin h,truncatedSize N (X i) w
  have hTm : Measurable T := Finset.measurable_sum _ (fun i hi => measurable_truncatedSize N (X i) (hXm i))
  have hsub : {w | q≤∑ i : Fin h,(X i w : ℝ≥0∞)}⊆
      (⋃ i : Fin h,{w | N<X i w}) ∪ {w | q≤T w} := by
    intro w hw
    by_cases hb : ∃ i : Fin h,N<X i w
    · exact Or.inl (mem_iUnion.mpr hb)
    · right
      have ht : T w=∑ i : Fin h,(X i w : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hh : X i w≤N := by by_contra hn; exact hb ⟨i,by omega⟩
        simp only [truncatedSize,ite_eq_left hh]
      change q≤T w
      rw [ht]
      exact hw
  have hint : (∫⁻ w,T w ∂μ)≤(h:ℝ≥0∞)*ENNReal.ofReal (2*C*(N:ℝ)^((1:ℝ)/2)) := by
    rw [show T=fun w => ∑ i : Fin h,truncatedSize N (X i) w from rfl,
      lintegral_finsetSum _ (fun i hi => measurable_truncatedSize N (X i) (hXm i))]
    calc
      _ ≤ ∑ _ : Fin h,ENNReal.ofReal (2*C*(N:ℝ)^((1:ℝ)/2)) :=
        Finset.sum_le_sum (fun i hi => atom_power_truncated_moment_bound μ (X i) (hXm i) C hC (hX i) N)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ μ ((⋃ i : Fin h,{w | N<X i w}) ∪ {w | q≤T w}) := measure_mono hsub
    _ ≤ μ (⋃ i : Fin h,{w | N<X i w})+μ {w | q≤T w} := measure_union_le _ _
    _ ≤ (∑ i : Fin h,μ {w | N<X i w})+(∫⁻ w,T w ∂μ)/q :=
      add_le_add (measure_iUnion_fintype_le μ _) (meas_ge_le_lintegral_div hTm.aemeasurable hq hqtop)
    _ ≤ _ := add_le_add (by
      calc
        _ ≤ ∑ _ : Fin h,ENNReal.ofReal (2*C*(N:ℝ)^(-((1:ℝ)/2))) :=
          Finset.sum_le_sum (fun i hi => atom_power_tail_bound μ (X i) C hC (hX i) N hN)
        _ = _ := by simp [nsmul_eq_mul]) (ENNReal.div_le_div_right hint q)

end WP.V5.Brownian.BC.PrefixMassTail


/-! Exact application to the original BC prefix mass. Uniform actual marginal
bounds and the proved literal mass sum identity supply every hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixMassTail
open Common Common.Followup PrefixSizeControl SpineSizeBounds

theorem finite_sum_bound_real_rhs (C : ℝ) (hC : 0≤C) (h N : ℕ) (hN : 0 < N)
    (ε : ℝ) (hε : 0<ε) :
    (h:ℝ≥0∞)*ENNReal.ofReal (2*C*(N:ℝ)^(-((1:ℝ)/2)))+
      ((h:ℝ≥0∞)*ENNReal.ofReal (2*C*(N:ℝ)^((1:ℝ)/2)))/ENNReal.ofReal (ε*(N:ℝ))=
        ENNReal.ofReal ((2*C+2*C/ε)*(h:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) := by
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hp : (N:ℝ)^((1:ℝ)/2)=(N:ℝ)*(N:ℝ)^(-((1:ℝ)/2)) := by
    calc
      _ = (N:ℝ)^(1+(-((1:ℝ)/2))) := by norm_num
      _ = _ := by rw [Real.rpow_add hNR,Real.rpow_one]
  rw [←ENNReal.ofReal_natCast h,←ENNReal.ofReal_mul (Nat.cast_nonneg h),
    ←ENNReal.ofReal_mul (Nat.cast_nonneg h),←ENNReal.ofReal_div_of_pos (mul_pos hε hNR),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [hp]
  field_simp

theorem actual_prefix_mass_power_tail_bound : ∃ C : ℝ,0<C ∧
    ∀ h : ℕ, ∀ θ : SpineType, ∀ N : ℕ,0 < N → ∀ ε : ℝ,0<ε →
      prefixMeasure h θ.val {p | ε*(N:ℝ)≤(prefixMass h p:ℝ)}≤
        ENNReal.ofReal ((2*C+2*C/ε)*(h:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) := by
  obtain ⟨C,hC,hAtoms⟩ := prefix_position_uniform_power_atom_bound
  refine ⟨C,hC,?_⟩
  intro h θ N hN ε hε
  let X : Fin h→PrefixData h→ℕ := fun i p => stepMass (p i)
  have hXm (i : Fin h) : Measurable (X i) := measurable_stepMass.comp (measurable_pi_apply i)
  have hX (i : Fin h) (m : ℕ) (hm : 0 < m) :
      prefixMeasure h θ.val {p | X i p=m}≤ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))) := hAtoms h θ i m hm
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have he : {p : PrefixData h | ENNReal.ofReal (ε*(N:ℝ))≤∑ i : Fin h,(X i p:ℝ≥0∞)}=
      {p | ε*(N:ℝ)≤(prefixMass h p:ℝ)} := by
    ext p
    simp only [mem_ofPred_eq]
    rw [←Nat.cast_sum,←prefixMass_eq_sum,←ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)]
  have hh := finite_sum_atom_power_bound (prefixMeasure h θ.val) h X hXm C hC.le hX N hN
    (ENNReal.ofReal (ε*(N:ℝ))) (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hε hNR)) ENNReal.ofReal_ne_top
  rw [he,finite_sum_bound_real_rhs C hC.le h N hN ε hε] at hh
  exact hh

end WP.V5.Brownian.BC.PrefixMassTail


/-! Actual prefix-mass concentration for every h_N=o(sqrt N), uniformly in
incoming type. This is a consequence of the proved quantitative bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.PrefixMassTail
open Common Common.Followup

theorem actual_growing_prefix_mass_vanishes (h : ℕ→ℕ) (θ : ℕ→SpineType)
    (hh : Tendsto (fun N : ℕ => (h N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N : ℕ => prefixMeasure (h N) (θ N).val
      {p | ε*(N:ℝ)≤(prefixMass (h N) p:ℝ)}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := actual_prefix_mass_power_tail_bound
  have hreal : Tendsto (fun N : ℕ => (2*C+2*C/ε)*(h N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc] using hh.const_mul (2*C+2*C/ε)
  have hENN : Tendsto (fun N : ℕ => ENNReal.ofReal ((2*C+2*C/ε)*(h N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))))
      atTop (𝓝 0) := by
    convert ENNReal.tendsto_ofReal hreal using 1
    simp only [ENNReal.ofReal_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hENN
  · exact Eventually.of_forall (fun _ => zero_le)
  · filter_upwards [eventually_atTop.mpr ⟨1,fun N hN => Nat.zero_lt_of_lt hN⟩] with N hN
    exact hbound (h N) (θ N) N hN ε hε

theorem measurableSet_prefixMass_ge (h : ℕ) (q : ℝ) :
    MeasurableSet {p : PrefixData h | q≤(prefixMass h p:ℝ)} := by
  exact measurableSet_le measurable_const
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_prefixMass h))

theorem source_prefixMass_event (θ : SpineType) (S : ClassicalSpineSource θ) (h : ℕ) (q : ℝ) :
    S.probability {w | q≤(prefixMass h (takePrefix h w.val):ℝ)}=
      prefixMeasure h θ.val {p | q≤(prefixMass h p:ℝ)} := by
  have hc := congrArg (fun μ => μ {p : PrefixData h | q≤(prefixMass h p:ℝ)}) (S.cylinders h)
  rw [Measure.map_apply (measurable_spinePrefix θ h) (measurableSet_prefixMass_ge h q)] at hc
  exact hc

theorem source_growing_prefix_mass_vanishes (θ : SpineType) (S : ClassicalSpineSource θ)
    (h : ℕ→ℕ) (hh : Tendsto (fun N : ℕ => (h N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N : ℕ => S.probability
      {w | ε*(N:ℝ)≤(prefixMass (h N) (takePrefix (h N) w.val):ℝ)}) atTop (𝓝 0) := by
  simpa only [source_prefixMass_event θ S] using
    actual_growing_prefix_mass_vanishes h (fun _ => θ) hh ε hε

end WP.V5.Brownian.BC.PrefixMassTail

