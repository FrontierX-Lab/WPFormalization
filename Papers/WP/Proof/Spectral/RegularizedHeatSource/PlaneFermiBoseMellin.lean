import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneFermiScalar
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The Bose part of the damped Fermi logarithm. The exact Dirichlet
factors are computed on the actual initial half-plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real
open scoped _root_.Topology

/-- The literal Bose kernel after applying the Fermi sine transform and
damping by the unshifted energy parameter. -/
def planeBoseLogKernel (u : ℝ) : ℝ := (exp u+1)/(2*(exp u-1)^2)

private theorem plane_bose_log_kernel_hasSum (u : ℝ) (hu : 0<u) :
    HasSum (fun n : ℕ => ((n:ℂ)+1/2)*(Real.exp (-((n:ℝ)+1)*u):ℂ))
      (planeBoseLogKernel u:ℂ) := by
  let x := exp (-u)
  have hX : ‖x‖<1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have hG := hasSum_geometric_of_norm_lt_one hX
  have hM := hasSum_coe_mul_geometric_of_norm_lt_one hX
  have h := (hM.add (hG.mul_left (1/2:ℝ))).mul_left x
  have hL : (fun n : ℕ => x*((n:ℝ)*x^n+(1/2)*x^n)) =
      (fun n : ℕ => ((n:ℝ)+1/2)*Real.exp (-((n:ℝ)+1)*u)) := by
    funext n
    unfold x
    rw [←Real.exp_nat_mul,show -((n:ℝ)+1)*u= -u+(n:ℝ)*(-u) by ring,Real.exp_add]
    ring
  have hR : x*(x/(1-x)^2+(1/2)*(1-x)⁻¹)=planeBoseLogKernel u := by
    unfold x planeBoseLogKernel
    have hN : Real.exp u≠0 := (Real.exp_pos _).ne'
    have hD : Real.exp u-1≠0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
    rw [Real.exp_neg]
    have hI : 1-(Real.exp u)⁻¹≠0 := by
      intro he
      have hh := sub_eq_zero.mp he
      apply hD
      calc
        exp u-1 = (exp u)*(1-(exp u)⁻¹) := by field_simp
        _ = 0 := by rw [he,mul_zero]
    field_simp
    ring
  rw [hL,hR] at h
  have hC := Complex.ofRealCLM.hasSum h
  simpa only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_natCast] using hC

/-- The actual Bose kernel is absolutely Mellin integrable on the
half-plane where the ordinary Dirichlet series converges. -/
theorem plane_bose_log_mellin_integrable (s : ℂ) (hs : 2<s.re) :
    IntegrableOn (fun u : ℝ => (u:ℂ)^(s-1)*(planeBoseLogKernel u:ℂ)) (Ioi 0) := by
  let f (u : ℝ) := (u:ℂ)^(s-1)*(planeBoseLogKernel u:ℂ)
  have hM : Measurable f := by unfold f planeBoseLogKernel; fun_prop
  have hn (u : ℝ) (hu : 0<u) : 0≤planeBoseLogKernel u := by unfold planeBoseLogKernel; positivity
  have hN (u : ℝ) (hu : 0<u) : ‖f u‖=u^(s.re-1)*planeBoseLogKernel u := by
    unfold f
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hu,Complex.sub_re,Complex.one_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn u hu)]
  have hNear : IntegrableOn f (Ioc (0:ℝ) 1) := by
    have hB : -1<s.re-3 := by linarith
    refine ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) hB).1.const_mul
      (exp 1)).mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with u hu
    rw [hN u hu.1]
    have he : u≤exp u-1 := by linarith [Real.add_one_le_exp u]
    have heN : 0<exp u-1 := hu.1.trans_le he
    have hNum : (exp u+1)/2≤exp 1 := by
      have h₁ := Real.exp_le_exp.mpr hu.2
      have h₂ : 1≤exp 1 := Real.one_le_exp (by norm_num)
      linarith
    have hK : planeBoseLogKernel u≤exp 1/u^2 := by
      unfold planeBoseLogKernel
      rw [←div_div]
      exact (div_le_div_of_nonneg_right hNum (by positivity)).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hu.1)
          (pow_le_pow_left₀ hu.1.le he 2))
    calc
      _ ≤ u^(s.re-1)*(exp 1/u^2) := mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hu.1.le _)
      _ = exp 1*(u^(s.re-1)/u^2) := by ring
      _ = exp 1*u^(s.re-3) := by
        rw [←Real.rpow_two,←Real.rpow_sub hu.1,show s.re-1-2=s.re-3 by ring]
  have hFar : IntegrableOn f (Ioi (1:ℝ)) := by
    let C := (1-exp (-1))⁻¹^2
    have hB : -1<s.re-1 := by linarith
    have hD : IntegrableOn (fun u : ℝ => C*(u^(s.re-1)*exp (-u))) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (b:=1) (p:=1) hB one_pos one_pos
      change Integrable _ (volume.restrict (Ioi (0:ℝ)))
      simpa only [Real.rpow_one,neg_one_mul] using h.const_mul C
    refine (hD.mono_set (Ioi_subset_Ioi zero_le_one)).mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with u hu
    have hu0 : 0<u := zero_lt_one.trans hu
    rw [hN u hu0]
    have hd : 0<1-exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hNum : (exp u+1)/2≤exp u := by linarith [Real.one_le_exp hu0.le]
    have hm : (1-exp (-1))*exp u≤exp u-1 := by
      have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hu.le)) (Real.exp_pos u).le
      rw [Real.exp_neg u,inv_mul_cancel₀ (Real.exp_pos u).ne'] at h
      linarith
    have hK : planeBoseLogKernel u≤C*exp (-u) := by
      unfold planeBoseLogKernel
      rw [←div_div]
      calc
        _ ≤ exp u/(exp u-1)^2 := div_le_div_of_nonneg_right hNum (by positivity)
        _ ≤ exp u/(((1-exp (-1))*exp u)^2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le
            (sq_pos_of_pos (mul_pos hd (Real.exp_pos _))) (pow_le_pow_left₀ (by positivity) hm 2)
        _ = _ := by
          unfold C
          rw [Real.exp_neg u,div_eq_mul_inv,mul_pow,mul_inv_rev,←inv_pow]
          have h := (Real.exp_pos u).ne'
          field_simp
    calc
      _ ≤ u^(s.re-1)*(C*exp (-u)) := mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hu0.le _)
      _ = _ := by ring
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hNear.union hFar

/-- The exact Mellin transform of the actual Bose logarithm kernel. -/
theorem plane_bose_log_mellin (s : ℂ) (hs : 2<s.re) :
    (∫ u in Ioi (0:ℝ), (u:ℂ)^(s-1)*(planeBoseLogKernel u:ℂ)) =
      Complex.Gamma s*(riemannZeta (s-1)-riemannZeta s/2) := by
  let p (n : ℕ) : ℝ := (n:ℝ)+1
  let a (n : ℕ) : ℂ := (n:ℂ)+1/2
  have hp (n : ℕ) : 0<p n := by unfold p; positivity
  have hps (n : ℕ) : (p n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hp n).ne'
  have hs1 : 1<(s-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hs0 : 1<s.re := (by norm_num : (1:ℝ)<2).trans hs
  have hR : Summable (fun n : ℕ => 1/(p n)^(s.re-1)) := by
    have hh := (Real.summable_one_div_nat_add_rpow 1 (s.re-1)).mpr (by linarith)
    apply hh.congr
    intro n
    simp only [p,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
  have hBounds (n : ℕ) : ‖a n‖/(p n)^s.re≤1/(p n)^(s.re-1) := by
    have hA : ‖a n‖≤p n := by
      unfold a p
      rw [←Complex.ofReal_natCast,←Complex.ofReal_ofNat,←Complex.ofReal_one,←Complex.ofReal_div,
        ←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      linarith
    calc
      _ ≤ p n/(p n)^s.re := div_le_div_of_nonneg_right hA (Real.rpow_nonneg (hp n).le _)
      _ = _ := by rw [Real.rpow_sub (hp n),Real.rpow_one,one_div_div]
  have hSum := hR.of_nonneg_of_le (fun n=>div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hp n).le _)) hBounds
  have h := hasSum_mellin (a:=a) (p:=p) (F:=fun u=>(planeBoseLogKernel u:ℂ))
    (fun n=>Or.inr (hp n)) (show 0<s.re by linarith)
    (fun u hu=>plane_bose_log_kernel_hasSum u hu) hSum
  have hAt (w : ℂ) (hw : 1<w.re) : Summable (fun n : ℕ => 1/(p n:ℂ)^w) := by
    have hZ := (Complex.summable_one_div_nat_cpow (p:=w)).mpr hw
    have hZ' := (summable_nat_add_iff (f:=fun n : ℕ=>1/(n:ℂ)^w) 1).mpr hZ
    simpa only [p,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast] using hZ'
  have hZEq (w : ℂ) (hw : 1<w.re) : (∑' n : ℕ, 1/(p n:ℂ)^w) = riemannZeta w := by
    simpa only [p,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast] using
      (zeta_eq_tsum_one_div_nat_add_one_cpow hw).symm
  have hA (n : ℕ) : a n/(p n:ℂ)^s = 1/(p n:ℂ)^(s-1)-(1/2)*(1/(p n:ℂ)^s) := by
    rw [Complex.cpow_sub s 1 (hps n),Complex.cpow_one,one_div_div]
    unfold a p
    push_cast
    ring
  change (mellin (fun u=>(planeBoseLogKernel u:ℂ)) s)=_
  calc
    _ = ∑' n : ℕ, Complex.Gamma s*a n/(p n:ℂ)^s := h.tsum_eq.symm
    _ = Complex.Gamma s*(∑' n : ℕ, a n/(p n:ℂ)^s) := by simp only [mul_div_assoc,tsum_mul_left]
    _ = _ := by
      simp_rw [hA]
      rw [(hAt (s-1) hs1).tsum_sub ((hAt s hs0).mul_left (1/2)),tsum_mul_left,hZEq (s-1) hs1,hZEq s hs0]
      ring

end WP.V5.Stage1.RegularizedHeat
