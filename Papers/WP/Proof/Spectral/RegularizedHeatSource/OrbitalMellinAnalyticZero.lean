import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergDerivativeAbelian
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveTimeLaplace
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The original zero-subtracted orbital Mellin J_X(w) at the determinant
parameter zero. Both endpoint cutoffs are exactly those of Appendix V. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real WP.Geometry.HyperbolicModel
open WP.Geometry.ActualOrientedPrimitive WP.V5.Stage1.OrbitalGaussian
open scoped _root_.Topology MatrixGroups UpperHalfPlane

variable (Γ : Subgroup SL(2,ℝ)) [hDisc : DiscreteTopology Γ] [hFree : IsCancelSMul Γ ℍ]

/-- The paper's complex orbital Mellin, with the genuine constant mode
subtracted precisely above time one. -/
def orientedOrbitalHeatMellin (w : ℂ) : ℂ :=
  (∫ t : ℝ in Ioo 0 1, (t:ℂ)^(w-1)*(actualOrientedOrbitalHeatReal Γ t:ℂ)) +
  ∫ t : ℝ in Ioi 1, (t:ℂ)^(w-1)*((actualOrientedOrbitalHeatReal Γ t-1:ℝ):ℂ)

omit hDisc hFree in
private theorem orbital_time_log_weight_integrable (k : ℕ)
    (hF : IntegrableOn (orientedOrbitalTimeDensity Γ) (Ioi (0:ℝ)))
    (hSmall : ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤1/2 →
      0≤actualOrientedOrbitalHeatReal Γ t ∧ actualOrientedOrbitalHeatReal Γ t≤C*exp (-a/t))
    (hLarge : ∃ δ : ℝ, 0<δ ∧
      IntegrableOn (fun t => exp (δ*t)*|(actualOrientedOrbitalHeatReal Γ t-1)/t|) (Ioi (1:ℝ))) :
    IntegrableOn (fun t => exp ((k:ℝ)*|log t|)*|orientedOrbitalTimeDensity Γ t|) (Ioi (0:ℝ)) := by
  obtain ⟨a,C,ha,hC,hS⟩ := hSmall
  obtain ⟨δ,hδ,hL⟩ := hLarge
  let F := orientedOrbitalTimeDensity Γ
  let B := actualOrientedOrbitalHeatReal Γ
  let H (t : ℝ) := exp ((k:ℝ)*|log t|)*|F t|
  let N : ℕ := k+1
  have hN : 0<(N:ℝ) := by positivity
  have hM {S : Set ℝ} (hS : S⊆Ioi (0:ℝ)) :
      AEStronglyMeasurable H (volume.restrict S) :=
    (by fun_prop : Measurable (fun t : ℝ => exp ((k:ℝ)*|log t|))).aestronglyMeasurable.mul
      (hF.mono_set hS).abs.aestronglyMeasurable
  have hFsmall (t : ℝ) (ht : t≤1) : F t=B t/t := by
    have h : t∉Ioi (1:ℝ) := not_lt_of_ge ht
    simp only [F,B,orientedOrbitalTimeDensity,indicator_of_notMem h,sub_zero]
  have hFlarge (t : ℝ) (ht : 1<t) : F t=(B t-1)/t := by
    simp only [F,B,orientedOrbitalTimeDensity,indicator_of_mem (show t∈Ioi (1:ℝ) from ht)]
  have heSmall (t : ℝ) (ht0 : 0<t) (ht1 : t≤1) : exp (|log t|)=t⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1),Real.exp_neg,Real.exp_log ht0]
  have hLoSet : Ioc (0:ℝ) (1/2) ⊆ Ioi 0 := fun _ h => h.1
  have hMidSet : Ioc (1/2:ℝ) 1 ⊆ Ioi 0 := fun _ h => (by norm_num : (0:ℝ)<1/2).trans h.1
  have hFarSet : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hNear : IntegrableOn H (Ioc (0:ℝ) (1/2)) := by
    have hConst : IntegrableOn (fun _ : ℝ => C*((N:ℝ)/a)^N) (Ioc (0:ℝ) (1/2)) :=
      integrable_const _
    refine hConst.mono' (hM hLoSet) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    have ht1 : t≤1 := ht.2.trans (by norm_num)
    have hB := hS t ht0 ht.2
    have hEt : exp (-a/t)≤((N:ℝ)*t/a)^N := by
      have hpos : 0<a/((N:ℝ)*t) := div_pos ha (mul_pos hN ht0)
      have hE : exp (-(a/((N:ℝ)*t)))≤(N:ℝ)*t/a := by
        rw [Real.exp_neg]
        have h := inv_anti₀ hpos (by linarith [Real.add_one_le_exp (a/((N:ℝ)*t))] :
          a/((N:ℝ)*t)≤exp (a/((N:ℝ)*t)))
        simpa only [inv_div] using h
      have hEq : exp (-a/t) = exp (-(a/((N:ℝ)*t)))^N := by
        rw [←Real.exp_nat_mul]
        congr 1
        field_simp
      rw [hEq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hE N
    change ‖H t‖≤C*((N:ℝ)/a)^N
    unfold H
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.exp_nat_mul,
      heSmall t ht0 ht1,hFsmall t ht1,abs_of_nonneg (div_nonneg hB.1 ht0.le)]
    calc
      _ ≤ (t⁻¹)^k*(C*((N:ℝ)*t/a)^N/t) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (hB.2.trans (mul_le_mul_of_nonneg_left hEt hC.le)) ht0.le) (by positivity)
      _ = _ := by
        rw [show (N:ℝ)*t/a=((N:ℝ)/a)*t by ring,mul_pow,show t^N=t^k*t from pow_succ _ _,
          inv_pow]
        field_simp
  have hMid : IntegrableOn H (Ioc (1/2:ℝ) 1) := by
    refine ((hF.mono_set hMidSet).abs.const_mul ((2:ℝ)^k)).mono' (hM hMidSet) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := hMidSet ht
    change ‖H t‖≤2^k*|F t|
    unfold H
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.exp_nat_mul,heSmall t ht0 ht.2]
    have hh : t⁻¹≤2 := by
      rw [←one_div]
      exact (div_le_iff₀ ht0).mpr (by linarith [ht.1])
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) hh k) (abs_nonneg _)
  have hFar : IntegrableOn H (Ioi (1:ℝ)) := by
    let D : ℝ := ((N:ℝ)/δ)^k
    refine (hL.const_mul D).mono' (hM hFarSet) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 := hFarSet ht
    change ‖H t‖≤D*(exp (δ*t)*|(B t-1)/t|)
    unfold H
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.exp_nat_mul,
      abs_of_nonneg (Real.log_nonneg ht.le),Real.exp_log ht0,hFlarge t ht]
    have ht' : t≤((N:ℝ)/δ)*exp (δ/(N:ℝ)*t) := by
      have hb : δ/(N:ℝ)*t≤exp (δ/(N:ℝ)*t) := by
        linarith [Real.add_one_le_exp (δ/(N:ℝ)*t)]
      calc
        t = ((N:ℝ)/δ)*(δ/(N:ℝ)*t) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    have hRatio : (k:ℝ)/(N:ℝ)≤1 := by
      apply (div_le_iff₀ hN).mpr
      simp [N]
    have hpk : t^k≤D*exp (δ*t) := by
      calc
        t^k ≤ (((N:ℝ)/δ)*exp (δ/(N:ℝ)*t))^k :=
          pow_le_pow_left₀ ht0.le ht' k
        _ = D*exp (δ*t*((k:ℝ)/(N:ℝ))) := by
          rw [mul_pow,←Real.exp_nat_mul]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg hδ.le ht0.le) hRatio)) (by
            unfold D
            positivity)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hpk (abs_nonneg _)
  change IntegrableOn H (Ioi (0:ℝ))
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one,←Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)≤1),integrableOn_union,integrableOn_union]
  exact ⟨⟨hNear,hMid⟩,hFar⟩

omit hDisc hFree in
private theorem oriented_orbital_mellin_density_split
    (w : ℂ) (hI : IntegrableOn
      (fun t => Complex.exp (w*(log t:ℂ))*(orientedOrbitalTimeDensity Γ t:ℂ)) (Ioi (0:ℝ))) :
    (orientedOrbitalHeatMellin Γ w =
      ∫ t in Ioi (0:ℝ), Complex.exp (w*(log t:ℂ))*(orientedOrbitalTimeDensity Γ t:ℂ)) ∧
      IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*(actualOrientedOrbitalHeatReal Γ t:ℂ)) (Ioo 0 1) ∧
      IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*((actualOrientedOrbitalHeatReal Γ t-1:ℝ):ℂ))
        (Ioi 1) := by
  let B := actualOrientedOrbitalHeatReal Γ
  let C := (Ioi (1:ℝ)).indicator (fun _=>(1:ℝ))
  let H (t : ℝ) := Complex.exp (w*(log t:ℂ))*(orientedOrbitalTimeDensity Γ t:ℂ)
  have hPoint (t : ℝ) (ht : 0<t) : H t = (t:ℂ)^(w-1)*((B t-C t:ℝ):ℂ) := by
    have htc : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
    unfold H orientedOrbitalTimeDensity
    rw [Complex.cpow_sub _ _ htc,Complex.cpow_one,Complex.cpow_def_of_ne_zero htc,
      ←Complex.ofReal_log ht.le,Complex.ofReal_div]
    change Complex.exp (w*(log t:ℂ))*(((B t-C t:ℝ):ℂ)/(t:ℂ)) =
      (Complex.exp ((log t:ℂ)*w)/(t:ℂ))*((B t-C t:ℝ):ℂ)
    rw [mul_comm (log t:ℂ) w]
    ring
  have hNear : IntegrableOn H (Ioc (0:ℝ) 1) := hI.mono_set Ioc_subset_Ioi_self
  have hFar : IntegrableOn H (Ioi (1:ℝ)) := hI.mono_set (Ioi_subset_Ioi zero_le_one)
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr (fun t ht ho => ho.not_ge ht.2)
  have hNearEq : EqOn H (fun t : ℝ => (t:ℂ)^(w-1)*(B t:ℂ)) (Ioc 0 1) := by
    intro t ht
    rw [hPoint t ht.1]
    have hz : t∉Ioi (1:ℝ) := not_lt_of_ge ht.2
    simp only [C,indicator_of_notMem hz,sub_zero]
  have hFarEq : EqOn H (fun t : ℝ => (t:ℂ)^(w-1)*((B t-1:ℝ):ℂ)) (Ioi 1) := by
    intro t ht
    rw [hPoint t (zero_lt_one.trans ht)]
    simp only [C,indicator_of_mem ht]
  refine ⟨?_, (hNear.congr_fun hNearEq measurableSet_Ioc).mono_set Ioo_subset_Ioc_self,
    hFar.congr_fun hFarEq measurableSet_Ioi⟩
  have hE₀ : (∫ t in Ioc (0:ℝ) 1,H t) = ∫ t : ℝ in Ioo 0 1,(t:ℂ)^(w-1)*(B t:ℂ) := by
    rw [←integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioc hNearEq
  have hE₁ : (∫ t in Ioi (1:ℝ),H t) = ∫ t : ℝ in Ioi 1,(t:ℂ)^(w-1)*((B t-1:ℝ):ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi hFarEq
  change _ = ∫ t in Ioi (0:ℝ), H t
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union hd measurableSet_Ioi hNear hFar,hE₀,hE₁]
  rfl

include hDisc hFree in
/-- On the original actual surface the printed orbital J_X(w) is
holomorphic at zero and takes exactly the zero-subtracted heat value. -/
theorem actual_oriented_orbital_mellin_analytic_zero
    (hSmallI : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hLargeI : IntegrableOn (fun t => (actualOrientedOrbitalHeatReal Γ t-1)/t) (Ioi (1:ℝ)))
    (hSmall : ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤1/2 →
      0≤actualOrientedOrbitalHeatReal Γ t ∧ actualOrientedOrbitalHeatReal Γ t≤C*exp (-a/t))
    (hLarge : ∃ δ : ℝ, 0<δ ∧
      IntegrableOn (fun t => exp (δ*t)*|(actualOrientedOrbitalHeatReal Γ t-1)/t|) (Ioi (1:ℝ))) :
    AnalyticAt ℂ (orientedOrbitalHeatMellin Γ) 0 ∧
      orientedOrbitalHeatMellin Γ 0=Complex.ofReal (orientedOrbitalHeatIntegral Γ) := by
  obtain ⟨hF,hJ⟩ := oriented_orbital_time_density_integral Γ hSmallI hLargeI
  have hExp : IntegrableOn (fun t => exp (1*|log t|)*|orientedOrbitalTimeDensity Γ t|)
      (Ioi (0:ℝ)) := by
    simpa only [Nat.cast_one] using orbital_time_log_weight_integrable Γ 1 hF hSmall hLarge
  have he (w : ℂ) (hw : |w.re|≤1) :=
    (oriented_orbital_mellin_density_split Γ w
      (positive_time_mellin_complex_integrable _ hF 1 hExp w hw)).1
  refine ⟨?_,?_⟩
  · apply (positive_time_mellin_analyticAt _ hF 1 one_pos hExp).congr
    have hn : ∀ᶠ z : ℂ in 𝓝 (0:ℂ), |z.re|<1 := by
      have h := (Complex.continuous_re.abs.continuousAt (x:=(0:ℂ))).tendsto
      rw [Complex.zero_re,abs_zero] at h
      exact h.eventually_lt_const one_pos
    filter_upwards [hn] with z hz
    exact (he z hz.le).symm
  · rw [he 0 (by norm_num)]
    simp only [zero_mul,Complex.exp_zero,one_mul,integral_complex_ofReal,hJ]

include hDisc hFree in
/-- The original orbital Mellin is entire under the fixed-source exponential
endpoint estimates, which supply all absolute Mellin moments. -/
theorem actual_oriented_orbital_mellin_entire
    (hSmallI : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hLargeI : IntegrableOn (fun t => (actualOrientedOrbitalHeatReal Γ t-1)/t) (Ioi (1:ℝ)))
    (hSmall : ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤1/2 →
      0≤actualOrientedOrbitalHeatReal Γ t ∧ actualOrientedOrbitalHeatReal Γ t≤C*exp (-a/t))
    (hLarge : ∃ δ : ℝ, 0<δ ∧
      IntegrableOn (fun t => exp (δ*t)*|(actualOrientedOrbitalHeatReal Γ t-1)/t|) (Ioi (1:ℝ))) :
    (∀ w : ℂ, AnalyticAt ℂ (orientedOrbitalHeatMellin Γ) w) ∧
      orientedOrbitalHeatMellin Γ 0=Complex.ofReal (orientedOrbitalHeatIntegral Γ) := by
  refine ⟨?_, (actual_oriented_orbital_mellin_analytic_zero Γ hSmallI hLargeI hSmall hLarge).2⟩
  intro w
  obtain ⟨k,hk⟩ := exists_nat_gt |w.re|
  obtain ⟨hF,_⟩ := oriented_orbital_time_density_integral Γ hSmallI hLargeI
  have hExp := orbital_time_log_weight_integrable Γ k hF hSmall hLarge
  apply (positive_time_mellin_analyticAt_of_bound _ hF (k:ℝ) hExp w hk).congr
  have hn : ∀ᶠ z : ℂ in 𝓝 w, |z.re|<(k:ℝ) :=
    (Complex.continuous_re.abs.continuousAt (x:=w)).tendsto.eventually_lt_const hk
  filter_upwards [hn] with z hz
  exact (oriented_orbital_mellin_density_split Γ z
    (positive_time_mellin_complex_integrable _ hF (k:ℝ) hExp z hz.le)).1.symm

include hDisc hFree in
/-- Each part of the literal orbital Mellin is absolutely integrable at
every complex parameter. -/
theorem actual_oriented_orbital_mellin_integrable
    (hSmallI : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hLargeI : IntegrableOn (fun t => (actualOrientedOrbitalHeatReal Γ t-1)/t) (Ioi (1:ℝ)))
    (hSmall : ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤1/2 →
      0≤actualOrientedOrbitalHeatReal Γ t ∧ actualOrientedOrbitalHeatReal Γ t≤C*exp (-a/t))
    (hLarge : ∃ δ : ℝ, 0<δ ∧
      IntegrableOn (fun t => exp (δ*t)*|(actualOrientedOrbitalHeatReal Γ t-1)/t|) (Ioi (1:ℝ)))
    (w : ℂ) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*(actualOrientedOrbitalHeatReal Γ t:ℂ)) (Ioo 0 1) ∧
      IntegrableOn (fun t : ℝ => (t:ℂ)^(w-1)*((actualOrientedOrbitalHeatReal Γ t-1:ℝ):ℂ))
        (Ioi 1) := by
  obtain ⟨k,hk⟩ := exists_nat_gt |w.re|
  obtain ⟨hF,_⟩ := oriented_orbital_time_density_integral Γ hSmallI hLargeI
  have hExp := orbital_time_log_weight_integrable Γ k hF hSmall hLarge
  exact (oriented_orbital_mellin_density_split Γ w
    (positive_time_mellin_complex_integrable _ hF (k:ℝ) hExp w hk.le)).2

end WP.V5.Stage1.RegularizedHeat
