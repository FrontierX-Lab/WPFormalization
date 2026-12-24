import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneMellinRemainder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.ZetaValues

/-! The positive-axis Fermi sine transform used to evaluate the
hyperbolic-plane logarithmic integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real Complex
open scoped _root_.Topology

theorem laplace_sine_integral (a u : ℝ) (ha : 0<a) :
    (∫ r in Ioi (0:ℝ), Real.exp (-a*r)*Real.sin (u*r))=u/(a^2+u^2) := by
  let c : ℂ := -(a:ℂ)+(u:ℂ)*Complex.I
  have hc : c.re<0 := by simpa [c,Complex.mul_re] using neg_neg_of_pos ha
  have hEq (r : ℝ) : (Complex.exp (c*(r:ℂ))).im=Real.exp (-a*r)*Real.sin (u*r) := by
    unfold c
    rw [Complex.exp_im]
    simp [Complex.mul_re,Complex.mul_im,mul_comm]
  have hi := integrableOn_exp_mul_complex_Ioi hc (0:ℝ)
  rw [show (∫ r in Ioi (0:ℝ), Real.exp (-a*r)*Real.sin (u*r))=
      (∫ r in Ioi (0:ℝ), Complex.exp (c*(r:ℂ))).im by
    change _ = RCLike.im (∫ r in Ioi (0:ℝ), Complex.exp (c*(r:ℂ)))
    rw [←integral_im hi]
    exact integral_congr_ae (ae_of_all _ (fun r=>(hEq r).symm))]
  rw [integral_exp_mul_complex_Ioi hc]
  simp only [ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div,Complex.neg_im,Complex.inv_im]
  unfold c
  simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply,pow_two]

private theorem exponential_first_moment {a : ℝ} (ha : 0<a) :
    (∫ r in Ioi (0:ℝ), r*Real.exp (-a*r))=(a^2)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) ha
  have hΓ : Real.Gamma 2=1 := by simp
  norm_num [Real.rpow_one,Real.rpow_neg,ha.le,Real.rpow_natCast,hΓ] at h
  simpa only [neg_mul] using h

private theorem plane_bose_hasSum_of_linear_bound (a C : ℝ) (ha : 0<a)
    (f : ℝ→ℝ) (hf : Measurable f) (hfB : ∀ r : ℝ, 0<r → |f r|≤C*r) :
    HasSum (fun n : ℕ => ∫ r in Ioi (0:ℝ), Real.exp (-(a*((n:ℝ)+1))*r)*f r)
      (∫ r in Ioi (0:ℝ), f r/(Real.exp (a*r)-1)) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let c (n : ℕ) : ℝ := a*((n:ℝ)+1)
  let F (n : ℕ) (r : ℝ) := Real.exp (-(c n)*r)*f r
  have hc (n : ℕ) : 0<c n := by unfold c; positivity
  have hR (n : ℕ) :
      IntegrableOn (fun r : ℝ => C*(r*Real.exp (-(c n)*r))) (Ioi 0) := by
    have h : IntegrableOn (fun r : ℝ => r*Real.exp (-(c n)*r)) (Ioi 0) := by
      simpa only [Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (by norm_num) one_pos (hc n))
    exact h.const_mul C
  have hBound (n : ℕ) (r : ℝ) (hr : 0<r) : ‖F n r‖≤C*(r*Real.exp (-(c n)*r)) := by
    rw [show F n r=Real.exp (-(c n)*r)*f r by rfl,Real.norm_eq_abs,abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have h : |f r| ≤ C*r := hfB r hr
    calc
      _ ≤ Real.exp (-(c n)*r)*(C*r) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by ring
  have hI (n : ℕ) : Integrable (F n) μ := by
    refine (hR n).mono' (by unfold F; fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with r hr
    exact hBound n r hr
  have hS : Summable (fun n : ℕ => ‖∫ r, ‖F n r‖ ∂μ‖) := by
    have hn₀ : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow (p:=2)).mpr (by norm_num)
    have hn₁ := (summable_nat_add_iff (f:=fun n : ℕ => (1:ℝ)/((n:ℝ)^2)) 1).mpr hn₀
    have hCmp : Summable (fun n : ℕ => (C/a^2)*(1/(((n:ℝ)+1)^2))) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hn₁.mul_left (C/a^2)
    apply hCmp.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
    have hh : (∫ r, ‖F n r‖ ∂μ) ≤ ∫ r, C*(r*Real.exp (-(c n)*r)) ∂μ := by
      refine integral_mono_ae (hI n).norm (hR n) ?_
      filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with r hr
      exact hBound n r hr
    refine hh.trans_eq ?_
    rw [integral_const_mul]
    change C*(∫ r in Ioi (0:ℝ), r*Real.exp (-(c n)*r))=_
    rw [exponential_first_moment (hc n)]
    unfold c
    rw [mul_pow,mul_inv_rev,div_eq_mul_inv,one_div]
    ring
  have hT := hasSum_integral_of_summable_integral_norm hI hS.of_norm
  have hGeo (r : ℝ) (hr : 0<r) :
      (∑' n : ℕ, F n r)=f r/(Real.exp (a*r)-1) := by
    let x := Real.exp (-a*r)
    have hX : ‖x‖<1 := by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hr)
    have hFx (n : ℕ) : F n r=(x*f r)*x^n := by
      unfold F c x
      rw [←Real.exp_nat_mul,show -(a*((n:ℝ)+1))*r=(-a*r)+(n:ℝ)*(-a*r) by ring,Real.exp_add]
      ring
    simp_rw [hFx,tsum_mul_left,tsum_geometric_of_norm_lt_one hX]
    unfold x
    have hX' : Real.exp (a*r)≠0 := (Real.exp_pos _).ne'
    have hD : Real.exp (a*r)-1≠0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hr))).ne'
    rw [show -a*r=-(a*r) by ring,Real.exp_neg]
    field_simp
  have hSumEq : (∫ r, (∑' n : ℕ,F n r) ∂μ) =
      ∫ r in Ioi (0:ℝ), f r/(Real.exp (a*r)-1) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with r hr
    exact hGeo r hr
  rw [hSumEq] at hT
  exact hT

/-- The positive-axis Bose sine transform is an absolutely justified sum
of explicit Laplace-sine integrals. -/
theorem plane_bose_sine_hasSum (a u : ℝ) (ha : 0<a) (hu : 0<u) :
    HasSum (fun n : ℕ => u/((a*((n:ℝ)+1))^2+u^2))
      (∫ r in Ioi (0:ℝ), Real.sin (u*r)/(Real.exp (a*r)-1)) := by
  have hF (r : ℝ) (hr : 0<r) : |Real.sin (u*r)| ≤ u*r := by
    simpa only [abs_of_nonneg (mul_nonneg hu.le hr.le)] using
      (Real.abs_sin_le_abs : |Real.sin (u*r)| ≤ |u*r|)
  have h := plane_bose_hasSum_of_linear_bound a u ha (fun r=>Real.sin (u*r)) (by fun_prop) hF
  simp_rw [fun n : ℕ => laplace_sine_integral (a*((n:ℝ)+1)) u (by positivity)] at h
  exact h

/-- The exact Bose sine transform follows from the library's
Mittag-Leffler expansion of cotangent on the imaginary ray. -/
theorem plane_bose_sine_exact (u : ℝ) (hu : 0<u) :
    (∫ r in Ioi (0:ℝ), Real.sin (u*r)/(Real.exp (2*Real.pi*r)-1)) =
      (1+Real.exp (-u))/(4*(1-Real.exp (-u)))-1/(2*u) := by
  let a : ℝ := u/(2*Real.pi)
  let x : ℂ := (a:ℂ)*Complex.I
  let b : ℝ := Real.exp (-u)
  have ha : 0<a := by unfold a; positivity
  have hb : b<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have hxR : x.re=0 := by simp [x,Complex.mul_re]
  have hxI : x.im=a := by simp [x,Complex.mul_im]
  have hx : x∈Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n,hn⟩
    have he := congrArg Complex.im hn
    rw [Complex.intCast_im,hxI] at he
    exact ha.ne' he.symm
  have hExp : Complex.exp (2*(Real.pi:ℂ)*Complex.I*x)=(b:ℂ) := by
    rw [show (2:ℂ)*(Real.pi:ℂ)*Complex.I*x=
        (2*(Real.pi:ℂ)*(a:ℂ))*(Complex.I*Complex.I) by unfold x; ring,
      Complex.I_mul_I]
    unfold a b
    push_cast
    rw [show (2:ℂ)*(Real.pi:ℂ)*((u:ℂ)/(2*(Real.pi:ℂ)))*(-1)=-(u:ℂ) by
      have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      field_simp]
  have hCot : ((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*x)).im =
      -Real.pi*((1+b)/(1-b)) := by
    rw [Complex.cot_pi_eq_exp_ratio,hExp]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul]
    rw [Complex.div_im]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,sub_zero,zero_add,add_zero]
    have hn := (sub_pos.mpr hb).ne'
    field_simp
    ring
  have hRec : ((1:ℂ)/x).im = -(1/a) := by
    rw [one_div,Complex.inv_im,Complex.normSq_apply,hxR,hxI,zero_mul,zero_add,one_div]
    field_simp
  have hcSum : HasSum (cotTerm x) ((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*x)-1/x) := by
    rw [cot_series_rep' hx]
    exact (summable_cotTerm hx).hasSum
  have hIm := Complex.imCLM.hasSum hcSum
  have hTerm (n : ℕ) :
      (cotTerm x n).im = -2*a/(a^2+((n:ℝ)+1)^2) := by
    simp only [cotTerm,Complex.add_im,one_div,Complex.inv_im,Complex.normSq_apply,
      Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.natCast_re,Complex.natCast_im,
      Complex.one_re,Complex.one_im,hxR,hxI,zero_add,add_zero,sub_zero,zero_sub,pow_two]
    ring_nf
  change HasSum (fun n : ℕ => (cotTerm x n).im)
    (((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*x)-1/x).im) at hIm
  rw [Complex.sub_im,hCot,hRec] at hIm
  simp_rw [hTerm] at hIm
  have hMul := hIm.mul_left (-4*Real.pi)⁻¹
  have hPoint (n : ℕ) : (-4*Real.pi)⁻¹*(-2*a/(a^2+((n:ℝ)+1)^2)) =
      u/((2*Real.pi*((n:ℝ)+1))^2+u^2) := by
    unfold a
    have hn : 0<((n:ℝ)+1) := by positivity
    have hπ : (0:ℝ)<Real.pi := Real.pi_pos
    field_simp
    ring
  simp_rw [hPoint] at hMul
  have hUniq := (plane_bose_sine_hasSum (2*Real.pi) u (by positivity) hu).unique hMul
  rw [hUniq]
  unfold a
  have hπ : (0:ℝ)<Real.pi := Real.pi_pos
  have hB : 0<1-b := sub_pos.mpr hb
  change _=(1+b)/(4*(1-b))-1/(2*u)
  field_simp
  ring

private theorem plane_bose_sine_integrable (a u : ℝ) (ha : 0<a) (hu : 0<u) :
    IntegrableOn (fun r : ℝ => Real.sin (u*r)/(Real.exp (a*r)-1)) (Ioi 0) := by
  have hS := plane_bose_sine_hasSum a u ha hu
  have hPos (n : ℕ) : 0<u/((a*((n:ℝ)+1))^2+u^2) := by positivity
  have hp := hS.summable.tsum_pos (fun n=>(hPos n).le) 0 (hPos 0)
  by_contra h
  rw [hS.tsum_eq,integral_undef h] at hp
  exact (lt_irrefl _ hp)

/-- The exact Fermi sine transform on the positive axis. This is the
kernel needed for the finite logarithmic determinant correction. -/
theorem plane_fermi_sine_exact (u : ℝ) (hu : 0<u) :
    (∫ r in Ioi (0:ℝ), Real.sin (u*r)/(Real.exp (2*Real.pi*r)+1)) =
      1/(2*u)-1/(4*Real.sinh (u/2)) := by
  let B (v r : ℝ) := Real.sin (v*r)/(Real.exp (2*Real.pi*r)-1)
  let C (r : ℝ) := Real.sin (u*r)/(Real.exp (4*Real.pi*r)-1)
  have hB : IntegrableOn (B u) (Ioi 0) := plane_bose_sine_integrable (2*Real.pi) u (by positivity) hu
  have hC : IntegrableOn C (Ioi 0) := plane_bose_sine_integrable (4*Real.pi) u (by positivity) hu
  have hE (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
      Real.sin (u*r)/(Real.exp (2*Real.pi*r)+1)=B u r-2*C r := by
    have hr0 : 0<r := hr
    let x := Real.exp (2*Real.pi*r)
    have hx : 1<x := Real.one_lt_exp_iff.mpr (by positivity)
    have hx₁ : x-1≠0 := (sub_pos.mpr hx).ne'
    have hx₂ : x+1≠0 := by positivity
    have hx₃ : x^2-1≠0 := by nlinarith
    have hP : Real.exp (4*Real.pi*r)=x^2 := by
      unfold x
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    unfold B C
    rw [hP]
    change Real.sin (u*r)/(x+1)=Real.sin (u*r)/(x-1)-2*(Real.sin (u*r)/(x^2-1))
    field_simp
    ring
  have hScale :
      (∫ r in Ioi (0:ℝ), C r) = (1/2:ℝ)*(∫ r in Ioi (0:ℝ), B (u/2) r) := by
    have h (r : ℝ) : C r=B (u/2) (2*r) := by
      unfold C B
      rw [show u/2*(2*r)=u*r by ring,show 2*Real.pi*(2*r)=4*Real.pi*r by ring]
    simp_rw [h]
    simpa only [mul_zero,smul_eq_mul,one_div] using
      integral_comp_mul_left_Ioi (B (u/2)) 0 (by norm_num : (0:ℝ)<2)
  rw [setIntegral_congr_fun measurableSet_Ioi hE,integral_sub hB (hC.const_mul 2),
    integral_const_mul,hScale]
  simp only [show (2:ℝ)*(1/2)=1 by norm_num,←mul_assoc,one_mul]
  unfold B
  rw [plane_bose_sine_exact u hu,plane_bose_sine_exact (u/2) (by positivity)]
  let b : ℝ := Real.exp (-(u/2))
  have hb₀ : 0<b := Real.exp_pos _
  have hb : b<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb₂ : b^2<1 := by nlinarith
  have he : Real.exp (-u)=b^2 := by
    unfold b
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hs : Real.sinh (u/2)=(b⁻¹-b)/2 := by
    rw [Real.sinh_eq]
    unfold b
    rw [Real.exp_neg,inv_inv]
  rw [he,hs]
  have hd₁ : 1-b≠0 := (sub_pos.mpr hb).ne'
  have hd₂ : 1-b^2≠0 := (sub_pos.mpr hb₂).ne'
  have hd₃ : b⁻¹-b≠0 := by
    rw [ne_eq,←one_div,sub_eq_zero]
    intro h
    have hh := (div_eq_iff hb₀.ne').mp h
    nlinarith [hb₂]
  change (1+b^2)/(4*(1-b^2))-1/(2*u)-((1+b)/(4*(1-b))-1/(2*(u/2))) =
    1/(2*u)-1/(4*((b⁻¹-b)/2))
  field_simp
  ring

private theorem plane_bose_first_moment (a : ℝ) (ha : 0<a) :
    (∫ r in Ioi (0:ℝ), r/(Real.exp (a*r)-1)) = Real.pi^2/(6*a^2) := by
  have hF (r : ℝ) (hr : 0<r) : |r| ≤ 1*r := by rw [abs_of_pos hr,one_mul]
  have h := plane_bose_hasSum_of_linear_bound a 1 ha id measurable_id hF
  have he (n : ℕ) : (∫ r in Ioi (0:ℝ), Real.exp (-(a*((n:ℝ)+1))*r)*(id r)) =
      1/(a^2)*(1/(((n:ℝ)+1)^2)) := by
    simp only [id_eq,mul_comm (Real.exp _)]
    rw [exponential_first_moment (by positivity),mul_pow,mul_inv_rev]
    ring
  simp_rw [he] at h
  have hZ : HasSum (fun n : ℕ => (1:ℝ)/(((n:ℝ)+1)^2)) (Real.pi^2/6) := by
    have hh := (hasSum_nat_add_iff (f:=fun n : ℕ => (1:ℝ)/(n:ℝ)^2) (g:=Real.pi^2/6) 1).mpr (by
      simpa using hasSum_zeta_two)
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  change (∫ r in Ioi (0:ℝ), id r/(Real.exp (a*r)-1))=_
  rw [h.unique (hZ.mul_left (1/a^2))]
  ring

/-- The exact first Fermi moment for the paper's spectral density. -/
theorem plane_fermi_first_moment :
    (∫ r in Ioi (0:ℝ), planeFermiWeight r)=1/48 := by
  let a := 2*Real.pi
  have ha : 0<a := by unfold a; positivity
  let f (b r : ℝ) := r/(Real.exp (b*r)-1)
  have hInt (b : ℝ) (hb : 0<b) : IntegrableOn (f b) (Ioi 0) := by
    by_contra hi
    have he := plane_bose_first_moment b hb
    change (∫ r in Ioi (0:ℝ), f b r)=_ at he
    rw [integral_undef hi] at he
    exact (ne_of_gt (by positivity : 0<Real.pi^2/(6*b^2))) he.symm
  have hE (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
      planeFermiWeight r=f a r-2*f (2*a) r := by
    have hr₀ : 0<r := hr
    let x := Real.exp (a*r)
    have hx : 1<x := Real.one_lt_exp_iff.mpr (mul_pos ha hr₀)
    have hx₁ : x-1≠0 := (sub_pos.mpr hx).ne'
    have hx₂ : x+1≠0 := by positivity
    have hx₃ : x^2-1≠0 := by nlinarith
    have hP : Real.exp ((2*a)*r)=x^2 := by
      unfold x
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    unfold planeFermiWeight f
    rw [hP]
    change r/(x+1)=r/(x-1)-2*(r/(x^2-1))
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hE,
    integral_sub (hInt a ha) ((hInt (2*a) (by positivity)).const_mul 2),integral_const_mul]
  unfold f
  rw [plane_bose_first_moment a ha,plane_bose_first_moment (2*a) (by positivity)]
  unfold a
  have hπ : Real.pi≠0 := Real.pi_pos.ne'
  field_simp
  ring

/-- Differentiating the actual sine transform recovers the weighted
cosine integral at every positive frequency. -/
theorem plane_fermi_cosine_exact (u : ℝ) (hu : 0<u) :
    (∫ r in Ioi (0:ℝ), Real.cos (u*r)*planeFermiWeight r) =
      -1/(2*u^2)+Real.cosh (u/2)/(8*(Real.sinh (u/2))^2) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let D (r : ℝ) := Real.exp (2*Real.pi*r)+1
  let f (v r : ℝ) := Real.sin (v*r)/D r
  let f' (v r : ℝ) := Real.cos (v*r)*planeFermiWeight r
  have hMeas (v : ℝ) : AEStronglyMeasurable (f v) μ := by
    unfold f D
    exact ((by fun_prop : Measurable (fun r : ℝ => Real.sin (v*r))).div
      (by fun_prop : Measurable (fun r : ℝ => Real.exp (2*Real.pi*r)+1))).aestronglyMeasurable
  have hFi : Integrable (f u) μ := by
    refine (plane_fermi_weight_integrable.const_mul u).mono' (hMeas u) ?_
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with r hr
    have hr₀ : 0<r := hr
    unfold f D planeFermiWeight
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0<Real.exp (2*Real.pi*r)+1),←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Real.abs_sin_le_abs : |Real.sin (u*r)| ≤ |u*r|).trans_eq
      (abs_of_nonneg (mul_nonneg hu.le hr₀.le))
  have hF'i : AEStronglyMeasurable (f' u) μ := by unfold f' planeFermiWeight; fun_prop
  have hD (v r : ℝ) : HasDerivAt (fun s=>f s r) (f' v r) v := by
    unfold f f' D planeFermiWeight
    convert (((hasDerivAt_id v).mul_const r).sin).div_const (Real.exp (2*Real.pi*r)+1) using 1
    · funext s
      rfl
    · simp only [id_eq]
      ring
  have hBound : ∀ᵐ r ∂μ, ∀ v∈(univ : Set ℝ), ‖f' v r‖≤planeFermiWeight r := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with r hr v _
    have hr₀ : 0<r := hr
    have hN := plane_fermi_weight_nonneg hr₀.le
    unfold f'
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hN]
    exact mul_le_of_le_one_left hN (Real.abs_cos_le_one _)
  have hDer := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=f) (F':=f')
    (bound:=planeFermiWeight) Filter.univ_mem
    (Eventually.of_forall hMeas) hFi hF'i hBound plane_fermi_weight_integrable
    (ae_of_all _ (fun r v _=>hD v r))).2
  have hu' : 0<u/2 := by positivity
  have hs : Real.sinh (u/2)≠0 := (Real.sinh_pos_iff.mpr hu').ne'
  let g (v : ℝ) := 1/(2*v)-1/(4*Real.sinh (v/2))
  have hg : HasDerivAt g (-1/(2*u^2)+Real.cosh (u/2)/(8*(Real.sinh (u/2))^2)) u := by
    have h₁ := ((hasDerivAt_id u).inv hu.ne').const_mul (1/2:ℝ)
    have hv : HasDerivAt (fun v : ℝ=>v/2) (1/2) u := by
      simpa only [id_eq,one_div] using (hasDerivAt_id u).div_const 2
    have h₂ := ((hv.sinh).inv hs).const_mul (1/4:ℝ)
    convert h₁.sub h₂ using 1
    · funext v
      unfold g
      simp only [Pi.inv_apply,id_eq,Pi.sub_apply,div_eq_mul_inv,mul_inv_rev,one_mul]
      ring
    · simp only [id_eq]
      ring
  have he : (fun v=>∫ r, f v r ∂μ)=ᶠ[𝓝 u] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact plane_fermi_sine_exact v hv
  exact (hDer.congr_of_eventuallyEq he.symm).unique hg

end WP.V5.Stage1.RegularizedHeat
