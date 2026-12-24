import Papers.WP.Proof.Spectral.FixedEnergy.PantsSpectrumMatching
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsConcentration
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-! Approximation by physical spectral prefix differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.FixedEnergy
open Set MeasureTheory Filter WP.V5.Task2.CriticalMoving
open scoped _root_.Topology CompactlySupported

local notation "E" => ActualOperator.LowEnergy

/-- A compact test has one compact energy prefix controlling all its later
step approximations. -/
private theorem exists_positive_test_prefix (f : C_c(E,ℝ)) :
    ∃ b : E, 0 < b.val ∧ ∀ x : E, ¬ x ≤ b → f x = 0 := by
  by_cases h : (tsupport f).Nonempty
  · obtain ⟨x,hx,hmax⟩ := f.hasCompactSupport.exists_isMaxOn h continuous_subtype_val.continuousOn
    let z : ℝ := (x.val + 1/4) / 2
    have hz : x.val ≤ z := by dsimp [z]; linarith [x.property.2]
    have hz₀ : 0 < z := by dsimp [z]; linarith [x.property.1]
    have hzt : z < 1/4 := by dsimp [z]; linarith [x.property.2]
    refine ⟨⟨z,hz₀.le,hzt⟩,hz₀,fun y hy => ?_⟩
    by_contra hn
    apply hy
    exact (show y.val ≤ x.val from hmax (subset_tsupport f hn)).trans hz
  · refine ⟨⟨1/8,by norm_num,by norm_num⟩,by norm_num,?_⟩
    intro y _
    by_contra hn
    exact h ⟨y,subset_tsupport f hn⟩

/-- A compact test can be approximated uniformly by a constant on the zero
atom and a finite family of adjacent half-open physical energy windows. -/
theorem compact_test_step_approx (f : C_c(E,ℝ)) (b : E) (hb : 0 < b.val)
    (hOut : ∀ x : E, ¬ x ≤ b → f x = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ edge : ℕ → E, Monotone edge ∧ edge 0 = ⟨0,by norm_num,by norm_num⟩ ∧
      edge N = b ∧ ∀ x : E,
      |f x - ((Iic (edge 0)).indicator (fun _ : E => f (edge 0)) x +
        ∑ j ∈ Finset.range N, (Ioc (edge j) (edge (j+1))).indicator (fun _ : E => f (edge (j+1))) x)|
      ≤ (Iic b).indicator (fun _ : E => ε) x := by
  classical
  have hUniform := (physical_lowEnergy_prefix_isCompact b).uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ,hδ,hUC⟩ := Metric.uniformContinuousOn_iff.mp hUniform ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (b.val / δ + 1)
  have hN₀ : 0 < (N : ℝ) := by linarith [div_pos hb hδ]
  have hWidth : b.val / N < δ := by
    apply (div_lt_iff₀ hN₀).mpr
    have hh : b.val / δ < N := by linarith
    simpa only [mul_comm δ] using (div_lt_iff₀ hδ).mp hh
  let z (i : ℕ) : ℝ := b.val / N * ((min i N : ℕ) : ℝ)
  have hz₀ (i : ℕ) : 0 ≤ z i := by dsimp only [z]; positivity [hb.le]
  have hzN : z N = b.val := by dsimp only [z]; rw [min_self,div_mul_cancel₀ _ hN₀.ne']
  have hzMono : Monotone z := fun i j hij =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_min_right N hij) (div_nonneg hb.le hN₀.le)
  have hzLe (i : ℕ) : z i ≤ b.val := by
    rw [← hzN]
    simp only [z,min_self]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right i N) (div_nonneg hb.le hN₀.le)
  let edge (i : ℕ) : E := ⟨z i,hz₀ i,(hzLe i).trans_lt b.property.2⟩
  have hMon : Monotone edge := hzMono
  have hzero : edge 0 = ⟨0,by norm_num,by norm_num⟩ := by apply Subtype.ext; simp [edge,z]
  have hMax : edge N = b := Subtype.ext hzN
  refine ⟨N,edge,hMon,hzero,hMax,?_⟩
  intro x
  by_cases hx : x ≤ b
  · rw [indicator_of_mem (show x ∈ Iic b from hx)]
    by_cases hx0 : x ≤ edge 0
    · have h0 : x = edge 0 := by rw [hzero] at hx0 ⊢; exact le_antisymm hx0 x.property.1
      subst x
      rw [indicator_of_mem (mem_Iic.mpr le_rfl)]
      have hw : (∑ j ∈ Finset.range N, (Ioc (edge j) (edge (j+1))).indicator
          (fun _ : E => f (edge (j+1))) (edge 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact indicator_of_notMem (fun h => (not_lt_of_ge (hMon (Nat.zero_le j))) h.1) _
      simp only [hw,add_zero,sub_self,abs_zero]
      exact hε.le
    · have hExists : ∃ j : ℕ, x ≤ edge j := ⟨N,hMax.symm ▸ hx⟩
      let i := Nat.find hExists
      have hi : x ≤ edge i := Nat.find_spec hExists
      have hiN : i ≤ N := Nat.find_min' hExists (hMax.symm ▸ hx)
      have hiP : 0 < i := by
        by_contra! h
        have he : i = 0 := by omega
        exact hx0 (he ▸ hi)
      let j := i-1
      have hji : j+1 = i := Nat.sub_add_cancel hiP
      have hjN : j < N := by omega
      have hbefore : edge j < x := lt_of_not_ge (Nat.find_min hExists (by omega : j < i))
      have hxj : x ∈ Ioc (edge j) (edge (j+1)) := ⟨hbefore,hji ▸ hi⟩
      have hother (k : ℕ) (hk : k ≠ j) : x ∉ Ioc (edge k) (edge (k+1)) := by
        intro h
        rcases lt_or_gt_of_ne hk with hkj | hjk
        · exact (not_lt_of_ge (h.2.trans (hMon (by omega : k+1 ≤ j)))) hbefore
        · exact (not_lt_of_ge (hxj.2.trans (hMon (by omega : j+1 ≤ k)))) h.1
      rw [indicator_of_notMem (show x ∉ Iic (edge 0) from hx0),zero_add,Finset.sum_eq_single j]
      · rw [indicator_of_mem hxj]
        apply (hUC x hx (edge (j+1))
          (show edge (j+1) ∈ Iic b from hMax ▸ hMon (by omega : j+1 ≤ N)) ?_).le
        change |x.val - (edge (j+1)).val| < δ
        have hxle : x.val ≤ (edge (j+1)).val := hxj.2
        rw [abs_of_nonpos (sub_nonpos.mpr hxle)]
        have hzstep : (edge (j+1)).val - (edge j).val = b.val / N := by
          change z (j+1) - z j = _
          dsimp only [z]
          rw [min_eq_left (show j+1 ≤ N by omega),min_eq_left hjN.le,Nat.cast_add,Nat.cast_one]
          ring
        have hh : (edge (j+1)).val - x.val ≤ (edge (j+1)).val - (edge j).val :=
          sub_le_sub_left (show (edge j).val ≤ x.val from hbefore.le) _
        linarith only [hh.trans_lt (hzstep ▸ hWidth)]
      · intro k _ hk
        exact indicator_of_notMem (hother k hk) _
      · exact fun h => (h (Finset.mem_range.mpr hjN)).elim
  · rw [hOut x hx,indicator_of_notMem (show x ∉ Iic b from hx)]
    have hz : x ∉ Iic (edge 0) := fun hx0 => hx (hMax ▸ hx0.trans (hMon (Nat.zero_le N)))
    rw [indicator_of_notMem hz,zero_add]
    have hs : (∑ j ∈ Finset.range N, (Ioc (edge j) (edge (j+1))).indicator
        (fun _ : E => f (edge (j+1))) x) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact indicator_of_notMem (fun h => hx (hMax ▸ h.2.trans (hMon (Finset.mem_range.mp hj)))) _
    rw [hs,sub_zero,abs_zero]


open scoped ENNReal

private def energyStep (f : E → ℝ) (e : ℕ → E) (N : ℕ) (x : E) : ℝ :=
  (Iic (e 0)).indicator (fun _ : E => f (e 0)) x +
    ∑ j ∈ Finset.range N, (Ioc (e j) (e (j+1))).indicator (fun _ : E => f (e (j+1))) x

private theorem prefix_indicator_integral (μ : Measure E) (t : E) (v : ℝ) :
    (∫ x, (Iic t).indicator (fun _ : E => v) x ∂μ) = v * (μ (Iic t)).toReal := by
  rw [integral_indicator measurableSet_Iic, integral_const, measureReal_restrict_apply_univ,
    measureReal_def, smul_eq_mul, mul_comm]

private theorem interval_indicator_prefix_sub (a b : E) (hab : a ≤ b) (v : ℝ) :
    (Ioc a b).indicator (fun _ : E => v) =
      fun x => (Iic b).indicator (fun _ : E => v) x - (Iic a).indicator (fun _ : E => v) x := by
  funext x
  by_cases hx : x ≤ a
  · have hxb : x ∈ Iic b := hx.trans hab
    rw [indicator_of_notMem (show x ∉ Ioc a b from fun h => not_lt_of_ge hx h.1),
      indicator_of_mem hxb, indicator_of_mem (show x ∈ Iic a from hx),sub_self]
  · by_cases hxb : x ≤ b
    · rw [indicator_of_mem (show x ∈ Ioc a b from ⟨lt_of_not_ge hx,hxb⟩),
        indicator_of_mem (show x ∈ Iic b from hxb),
        indicator_of_notMem (show x ∉ Iic a from hx),sub_zero]
    · rw [indicator_of_notMem (show x ∉ Ioc a b from fun h => hxb h.2),
        indicator_of_notMem (show x ∉ Iic b from hxb),
        indicator_of_notMem (show x ∉ Iic a from hx),sub_zero]

private theorem energyStep_integral (f : E → ℝ) (e : ℕ → E) (N : ℕ) (he : Monotone e)
    (μ : Measure E) (hμ : μ (Iic (e N)) ≠ ⊤) :
    Integrable (energyStep f e N) μ ∧
      (∫ x, energyStep f e N x ∂μ) =
        f (e 0) * (μ (Iic (e 0))).toReal + ∑ j ∈ Finset.range N,
          f (e (j+1)) * ((μ (Iic (e (j+1)))).toReal - (μ (Iic (e j))).toReal) := by
  have hI (t : E) (ht : t ≤ e N) (c : ℝ) :
      Integrable ((Iic t).indicator (fun _ : E => c)) μ :=
    (integrable_indicator_iff measurableSet_Iic).mpr
      (integrableOn_const (ne_top_of_le_ne_top hμ (measure_mono (Iic_subset_Iic.mpr ht))))
  have hJ (j : ℕ) (hj : j ∈ Finset.range N) :
      Integrable ((Ioc (e j) (e (j+1))).indicator (fun _ : E => f (e (j+1)))) μ := by
    have hlt := Finset.mem_range.mp hj
    rw [interval_indicator_prefix_sub _ _ (he (Nat.le_succ j))]
    exact (hI _ (he (by omega)) _).sub (hI _ (he hlt.le) _)
  unfold energyStep
  use (hI _ (he (Nat.zero_le N)) _).add (integrable_finsetSum _ hJ)
  rw [integral_add (hI _ (he (Nat.zero_le N)) _) (integrable_finsetSum _ hJ),
    prefix_indicator_integral, integral_finsetSum _ hJ]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp hj
  rw [interval_indicator_prefix_sub _ _ (he (Nat.le_succ j)),
    integral_sub (hI _ (he (by omega)) _) (hI _ (he hlt.le) _),
    prefix_indicator_integral,prefix_indicator_integral]
  ring

private theorem energyStep_integral_error (f : C_c(E,ℝ)) (e : ℕ → E) (N : ℕ) (he : Monotone e)
    (ε : ℝ) (_hε : 0 ≤ ε) (hApprox : ∀ x : E, |f x - energyStep f e N x| ≤
      (Iic (e N)).indicator (fun _ : E => ε) x)
    (μ : Measure E) (hμ : μ (Iic (e N)) ≠ ⊤) :
    |(∫ x, f x ∂μ) - (∫ x, energyStep f e N x ∂μ)| ≤ ε * (μ (Iic (e N))).toReal := by
  obtain ⟨hS,_⟩ := energyStep_integral f e N he μ hμ
  let majorant := (Iic (e N)).indicator (fun _ : E => ε)
  have hM : Integrable majorant μ :=
    (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_const hμ)
  have hD : Integrable (fun x => f x - energyStep f e N x) μ :=
    hM.mono' (f.continuous.measurable.aemeasurable.sub hS.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hApprox x)
  have hF : Integrable f μ := by
    have heq : ((fun x => f x - energyStep f e N x) + energyStep f e N) = ⇑f := by
      funext x
      exact sub_add_cancel _ _
    rw [← heq]
    exact hD.add hS
  rw [← integral_sub hF hS, ← prefix_indicator_integral]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hD.norm hM fun x => by
    rw [Real.norm_eq_abs]
    exact hApprox x)


/-- On the physical low-energy interval, normalized closed-prefix L¹ limits
extend to every continuous compact test. Finiteness and integrability are
recorded on the same original family of measures. -/
theorem compact_energy_L1_of_prefix {Ω : ℕ → Type*} [∀ g, MeasurableSpace (Ω g)]
    (prob : (g : ℕ) → Measure (Ω g))
    (hProb : ∀ᶠ g in atTop, IsProbabilityMeasure (prob g))
    (μ : (g : ℕ) → Ω g → Measure E) (ν : Measure E) (d : ℕ → ℝ)
    (hd : ∀ᶠ g in atTop, 0 < d g)
    (hμ : ∀ᶠ g in atTop, ∀ ω t, μ g ω (Iic t) ≠ ⊤)
    (hν : ∀ t, ν (Iic t) ≠ ⊤)
    (hPrefix : ∀ t : E,
      (∀ᶠ g in atTop, Integrable (fun ω => (μ g ω (Iic t)).toReal / d g) (prob g)) ∧
      Tendsto (fun g => ∫ ω, |(μ g ω (Iic t)).toReal / d g - (ν (Iic t)).toReal| ∂prob g)
        atTop (𝓝 0))
    (f : C_c(E,ℝ))
    (hI : ∀ᶠ g in atTop, Integrable (fun ω => (∫ x, f x ∂μ g ω) / d g) (prob g)) :
    Tendsto (fun g => ∫ ω, |(∫ x, f x ∂μ g ω) / d g - ∫ x, f x ∂ν| ∂prob g)
      atTop (𝓝 0) := by
  let p (g : ℕ) (ω : Ω g) (t : E) := (μ g ω (Iic t)).toReal / d g
  let q (t : E) := (ν (Iic t)).toReal
  let r (t : E) (g : ℕ) (ω : Ω g) := |p g ω t - q t|
  have hR (t : E) : Tendsto (fun g => ∫ ω, r t g ω ∂prob g) atTop (𝓝 0) := (hPrefix t).2
  obtain ⟨b,hb,hOut⟩ := exists_positive_test_prefix f
  have hq : 0 ≤ q b := ENNReal.toReal_nonneg
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε := η / (4 * (1 + 2 * q b))
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨N,e,he,_,hEnd,hApprox⟩ := compact_test_step_approx f b hb hOut ε hε
  let s := energyStep f e N
  have hAp (x : E) : |f x - s x| ≤ (Iic (e N)).indicator (fun _ : E => ε) x := by
    rw [hEnd]
    exact hApprox x
  let V (g : ℕ) (ω : Ω g) := |f (e 0)| * r (e 0) g ω + ∑ j ∈ Finset.range N,
    |f (e (j+1))| * (r (e (j+1)) g ω + r (e j) g ω)
  let R (g : ℕ) := |f (e 0)| * (∫ ω, r (e 0) g ω ∂prob g) + ∑ j ∈ Finset.range N,
    |f (e (j+1))| * ((∫ ω, r (e (j+1)) g ω ∂prob g) + ∫ ω, r (e j) g ω ∂prob g)
  have hL : Tendsto R atTop (𝓝 0) := by
    have h0 := (hR (e 0)).const_mul |f (e 0)|
    have hs := tendsto_finsetSum (Finset.range N) (fun j _ =>
      ((hR (e (j+1))).add (hR (e j))).const_mul |f (e (j+1))|)
    simpa only [R,add_zero,mul_zero,Finset.sum_const_zero] using h0.add hs
  have hFamily : ∀ᶠ g in atTop, ∀ j : Fin (N+1), Integrable (fun ω => p g ω (e j.val)) (prob g) := by
    apply Filter.eventually_all.mpr
    exact fun j => (hPrefix (e j.val)).1
  filter_upwards [hProb,hd,hμ,hI,hFamily,(hPrefix b).1,
    (hR b).eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    hL.eventually_lt_const (show 0 < η/2 by positivity)] with g hP hg hfinite hφ hFam hbI hbRate hV
  let _ := hP
  have hPfx (j : ℕ) (hj : j ≤ N) : Integrable (fun ω => p g ω (e j)) (prob g) :=
    hFam ⟨j,by omega⟩
  have hErr (j : ℕ) (hj : j ≤ N) : Integrable (r (e j) g) (prob g) :=
    ((hPfx j hj).sub (integrable_const _)).abs
  have hR0 := (hErr 0 (Nat.zero_le N)).const_mul |f (e 0)|
  have hRJ (j : ℕ) (hj : j ∈ Finset.range N) : Integrable
      (fun ω => |f (e (j+1))| * (r (e (j+1)) g ω + r (e j) g ω)) (prob g) := by
    have h := Finset.mem_range.mp hj
    exact ((hErr (j+1) (by omega)).add (hErr j h.le)).const_mul _
  have hIV : Integrable (V g) (prob g) := hR0.add (integrable_finsetSum _ hRJ)
  have hVeq : (∫ ω, V g ω ∂prob g) = R g := by
    unfold V R
    rw [integral_add hR0 (integrable_finsetSum _ hRJ),integral_const_mul,integral_finsetSum _ hRJ]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    rw [integral_const_mul, integral_add (hErr (j+1) (by omega)) (hErr j h.le)]
  have hPbound : (∫ ω, p g ω b ∂prob g) ≤ 1 + q b := by
    have hi : Integrable (r b g) (prob g) := (hbI.sub (integrable_const _)).abs
    calc
      _ ≤ ∫ ω, r b g ω + q b ∂prob g :=
        integral_mono hbI (hi.add (integrable_const _)) (fun ω => by
          dsimp only [r]; linarith [le_abs_self (p g ω b - q b)])
      _ ≤ _ := by rw [integral_add hi (integrable_const _),integral_const]; simpa using hbRate.le
  obtain ⟨_, hSn⟩ := energyStep_integral f e N he ν (hν (e N))
  have hPoint (ω : Ω g) : |(∫ x, f x ∂μ g ω) / d g - ∫ x, f x ∂ν| ≤
      V g ω + ε * p g ω b + ε * q b := by
    obtain ⟨_,hSm⟩ := energyStep_integral f e N he (μ g ω) (hfinite ω (e N))
    have hStep : (∫ x, s x ∂μ g ω) / d g - ∫ x, s x ∂ν =
        f (e 0) * (p g ω (e 0) - q (e 0)) + ∑ j ∈ Finset.range N, f (e (j+1)) *
          ((p g ω (e (j+1)) - q (e (j+1))) - (p g ω (e j) - q (e j))) := by
      dsimp only [s]
      rw [hSm,hSn,add_div,Finset.sum_div,add_sub_add_comm,← Finset.sum_sub_distrib]
      congr 1
      · dsimp only [p,q]; ring
      · apply Finset.sum_congr rfl
        intro j _
        dsimp only [p,q]
        ring
    have hStepBound : |(∫ x, s x ∂μ g ω) / d g - ∫ x, s x ∂ν| ≤ V g ω := by
      rw [hStep]
      dsimp only [V]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      apply add_le_add le_rfl
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    have h₁ := energyStep_integral_error f e N he ε hε.le hAp (μ g ω) (hfinite ω (e N))
    have h₂ := energyStep_integral_error f e N he ε hε.le hAp ν (hν (e N))
    rw [hEnd] at h₁ h₂
    let A := (∫ x, f x ∂μ g ω) - (∫ x, s x ∂μ g ω)
    let B := (∫ x, s x ∂μ g ω) / d g - ∫ x, s x ∂ν
    let C := (∫ x, s x ∂ν) - (∫ x, f x ∂ν)
    have hA : |A / d g| ≤ ε * p g ω b := by
      rw [abs_div, abs_of_pos hg, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h₁ hg.le
    have hC : |C| ≤ ε * q b := (abs_sub_comm _ _).trans_le h₂
    have heq : (∫ x, f x ∂μ g ω) / d g - ∫ x, f x ∂ν = B + A / d g + C := by
      dsimp only [A,B,C]
      ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hStepBound hA)) hC)
  let ave := ∫ ω, |(∫ x, f x ∂μ g ω) / d g - ∫ x, f x ∂ν| ∂prob g
  have ha : ave ≤ R g + ε * (1 + 2*q b) := by
    calc
      _ ≤ ∫ ω, V g ω + ε * p g ω b + ε * q b ∂prob g :=
        integral_mono ((hφ.sub (integrable_const _)).abs)
          ((hIV.add (hbI.const_mul _)).add (integrable_const _)) hPoint
      _ = R g + ε * (∫ ω, p g ω b ∂prob g) + ε * q b := by
        have hAdd := integral_add (μ := prob g)
          (f := fun ω => V g ω + ε * p g ω b) (g := fun _ : Ω g => ε * q b)
          (hIV.add (hbI.const_mul _)) (integrable_const _)
        have hAdd' := integral_add (μ := prob g)
          (f := V g) (g := fun ω => ε * p g ω b) hIV (hbI.const_mul _)
        rw [hAdd,hAdd',hVeq,integral_const_mul,integral_const]
        simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hPbound hε.le
        linarith
  change dist ave 0 < η
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hεeq : ε * (1 + 2*q b) = η / 4 := by
    dsimp only [ε]
    field_simp [show 1 + 2*q b ≠ 0 by positivity]
  rw [hεeq] at ha
  linarith


universe u v w z
open WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.FullMultiplicity
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.NativeFullAssembly
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers

private theorem mean_absolute_error_probability {Ω : ℕ → Type*}
    [∀ g, MeasurableSpace (Ω g)] (p : ∀ g, Measure (Ω g))
    (hfin : ∀ g, IsFiniteMeasure (p g)) (Y : ∀ g, Ω g → ℝ) (a : ℝ)
    (hI : ∀ᶠ g in atTop, Integrable (Y g) (p g))
    (hL : Tendsto (fun g => ∫ x, |Y g x - a| ∂p g) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun g => p g {x | ε < |Y g x - a|}) atTop (𝓝 0) := by
  have hReal : Tendsto (fun g => (p g).real {x | ε < |Y g x - a|}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
      (by simpa only [zero_div] using hL.div_const ε)
    filter_upwards [hI] with g hg
    let _ := hfin g
    have hMarkov := mul_meas_ge_le_integral_of_nonneg
      (μ := p g) (f := fun x => |Y g x - a|) (ae_of_all _ fun _ => abs_nonneg _)
      ((hg.sub (integrable_const _)).abs) ε
    have hsub : (p g).real {x | ε < |Y g x - a|} ≤ (p g).real {x | ε ≤ |Y g x - a|} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => (show ε < |Y g x - a| from hx).le)
    apply (le_div_iff₀ hε).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hsub hε.le).trans hMarkov
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hReal
  rw [ENNReal.ofReal_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro g
  let _ := hfin g
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Transfer actual prefix laws to compact spectral tests on the same WP surface. -/
theorem actual_fixed_energy_compact_L1_of_prefix {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    {B : SourceBundle A.ambient A.complete_domain}
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hGraph : SourceGraphCertificates W)
    (n : ℕ → ℕ)
    (hSub : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (hPrefix : ∀ t : E,
      (∀ᶠ g in atTop, Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
        actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g)) (wpProbability G g (n g))) ∧
      Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
        |actualPositiveEnergyPrefixCount W hGraph X t / ((n g : ℝ)^2/g) -
          (fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F) (Iic t)).toReal|
          ∂wpProbability G g (n g)) atTop (𝓝 0))
    (f : C_c(E,ℝ)) :
    let ν := fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F)
    let d (g : ℕ) := (n g : ℝ)^2 / g
    let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := actualPositiveEnergyTest W hGraph g (n g) X f / d g
    (∀ᶠ g in atTop, Integrable (Z g) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X, |Z g X - ∫ e, f e ∂ν| ∂wpProbability G g (n g)) atTop (𝓝 0) ∧
    Tendsto (fun g => ∫ X, Z g X ∂wpProbability G g (n g)) atTop (𝓝 (∫ e, f e ∂ν)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun g => wpProbability G g (n g) {X | ε < |Z g X - ∫ e, f e ∂ν|}) atTop (𝓝 0)) := by
  dsimp only
  have hn := pants_fast_cusps_tendsto_atTop n hFast
  let ν := fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F)
  let d (g : ℕ) := (n g : ℝ)^2 / g
  let p (g : ℕ) := wpProbability G g (n g)
  let μ (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) : Measure E :=
    if hs : Stable g (n g) then
      ActualOperator.lowEnergyMeasure (sourceLift W g (n g) hs X).group (hGraph g (n g) hs X)
    else 0
  have hTest (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :
      (∫ e, f e ∂μ g X) = actualPositiveEnergyTest W hGraph g (n g) X f := by
    dsimp only [μ,actualPositiveEnergyTest]
    split_ifs <;> simp
  have hCount (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) (t : E) :
      (μ g X (Iic t)).toReal = actualPositiveEnergyPrefixCount W hGraph X t := by
    dsimp only [μ,actualPositiveEnergyPrefixCount]
    split_ifs <;> simp
  have hMean := actual_fixed_energy_expected_spectrum G H A B W D S RH hGraph F BG J PC h
    (fun g => g) n tendsto_id hFast hSub f
  have hμ : ∀ᶠ g in atTop, ∀ X t, μ g X (Iic t) ≠ ⊤ := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with g hg
    have hs : Stable g (n g) := by unfold Stable; omega
    intro X t
    dsimp only [μ]
    rw [dite_eq_left hs]
    exact actual_positive_energy_prefix_finite W hGraph S RH hs X t
  let _ : IsFiniteMeasureOnCompacts ν := (fixedEnergyLimitMeasure_regular (SchulzeExact.positiveFamily F)).1
  have hν (t : E) : ν (Iic t) ≠ ⊤ := (physical_lowEnergy_prefix_isCompact t).measure_lt_top.ne
  have hd : ∀ᶠ g in atTop, 0 < d g := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hn.eventually_ge_atTop 1] with g hg hng
    dsimp only [d]
    exact div_pos (sq_pos_of_pos (by exact_mod_cast (show 0 < n g by omega)))
      (by exact_mod_cast (show 0 < g by omega))
  have hL1 := compact_energy_L1_of_prefix p (WP.Spectral.wpProbability_eventually_probability P G n
    (hn.eventually_ge_atTop 1)) μ ν d hd hμ hν (fun t => by simpa only [p,d,ν,hCount] using hPrefix t) f
    (by simpa only [p,d,hTest] using hMean.1)
  have hL : Tendsto (fun g => ∫ X, |actualPositiveEnergyTest W hGraph g (n g) X f / d g -
      ∫ e, f e ∂ν| ∂p g) atTop (𝓝 0) := by
    simpa only [hTest] using hL1
  exact ⟨hMean.1,hL,hMean.2,mean_absolute_error_probability p (fun g => wpProbability_isFinite G g (n g)) _ _ hMean.1 hL⟩

/-- Theorem 19.1, including the original (19.2) mean absolute error for every
continuous compact physical-energy test, the corresponding mean limit,
and convergence in probability against every such test. -/
theorem actual_fixed_energy_compact_L1 {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    {B : SourceBundle A.ambient A.complete_domain}
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (hGraph : SourceGraphCertificates W)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ)
    (hSub : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (hFast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (h : HuangBump)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3) (pants₀ : ReferencePants R₀ P₀ 0)
    (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (b g) W hs)
    (f : C_c(E,ℝ)) :
    let ν := fixedEnergyLimitMeasure (SchulzeExact.positiveFamily F)
    let d (g : ℕ) := (n g : ℝ)^2 / g
    let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := actualPositiveEnergyTest W hGraph g (n g) X f / d g
    (∀ᶠ g in atTop, Integrable (Z g) (wpProbability G g (n g))) ∧
    Tendsto (fun g => ∫ X, |Z g X - ∫ e, f e ∂ν| ∂wpProbability G g (n g)) atTop (𝓝 0) ∧
    Tendsto (fun g => ∫ X, Z g X ∂wpProbability G g (n g)) atTop (𝓝 (∫ e, f e ∂ν)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun g => wpProbability G g (n g) {X | ε < |Z g X - ∫ e, f e ∂ν|}) atTop (𝓝 0)) := by
  have hn := pants_fast_cusps_tendsto_atTop n hFast
  exact actual_fixed_energy_compact_L1_of_prefix W D hGraph n hSub hFast S RH F BG J PC h
    (actual_fixed_energy_prefix_L1_all W D hGraph T AC MI n hn hSub hFast
      Cuts S RH F BG J PC h BGCut R₀ P₀ pants₀ b hLabels) f

end WP.V5.Stage1.FixedEnergy
