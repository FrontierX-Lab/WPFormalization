import Papers.WP.Proof.Analysis.V5Foundations.InitialHCanonicalProduct
import Papers.WP.Proof.Analysis.V5Foundations.PositiveRootResolventCoefficients
/-! The actual H0 logarithmic coefficients equal the reciprocal power sums
of its own roots. Both the normal resolvent sum and the product identity are
used; no coefficient/root dictionary is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsInitialHProof
open WP.Analysis Set MeasureTheory Filter
open scoped Topology

lemma initial_h_resolvent_germ (ρ:ℕ→ℝ) (hm:StrictMono ρ) (hp:∀j,0<ρ j)
    (hs:Summable (fun j => (ρ j)⁻¹))
    (hprod:∀z:ℂ,HasProd (fun j => 1-z/(ρ j:ℂ)) (H 0 z)) :
    (fun z:ℂ => ∑'j,((ρ j:ℂ)-z)⁻¹)=ᶠ[𝓝 0]
      (fun z => -deriv (H 0) z/H 0 z) := by
  have hsn : Summable (fun j => ‖(ρ j:ℂ)‖⁻¹) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp _)] using hs
  have hloc : MultipliableLocallyUniformlyOn (fun (j:ℕ) (z:ℂ) => 1-z/(ρ j:ℂ)) univ := by
    apply HasProdLocallyUniformlyOn.multipliableLocallyUniformlyOn
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K _ hK
    exact genusZeroProduct_hasProdUniformlyOn _ hsn K hK
  have hEq : (fun z:ℂ => ∏' j : ℕ, (1-z/(ρ j:ℂ)))=H 0 := funext (fun z => (hprod z).tprod_eq)
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0<ρ 0/2 from div_pos (hp 0) (by norm_num))] with z hz
  have hnorm : ‖z‖≤ρ 0/2 := by
    have hh : ‖z‖<ρ 0/2 := by simpa using hz
    exact hh.le
  have hbound (j:ℕ) : ‖((ρ j:ℂ)-z)⁻¹‖≤2*(ρ j)⁻¹ ∧ (ρ j:ℂ)-z≠0 :=
    positive_resolvent_bound _ (ρ 0) (hp 0) (hm.monotone (Nat.zero_le j)) z hnorm
  have hfac (j:ℕ) : 1-z/(ρ j:ℂ)≠0 := by
    intro he
    have hj : (ρ j:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hp j))
    apply (hbound j).2
    field_simp [hj] at he
    linear_combination he
  have hterm (j:ℕ) : logDeriv (fun z:ℂ => 1-z/(ρ j:ℂ)) z= -((ρ j:ℂ)-z)⁻¹ := by
    have hd := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).div_const (ρ j:ℂ))
    change HasDerivAt (fun z:ℂ => 1-z/(ρ j:ℂ)) _ z at hd
    change deriv (fun z:ℂ => 1-z/(ρ j:ℂ)) z/(1-z/(ρ j:ℂ))= _
    rw [hd.deriv]
    field_simp [(hbound j).2,Complex.ofReal_ne_zero.mpr (ne_of_gt (hp j)),hfac j]
    ring
  have hsf : Summable (fun j => ((ρ j:ℂ)-z)⁻¹) :=
    Summable.of_norm_bounded (hs.mul_left 2) (fun j => (hbound j).1)
  have hslog : Summable (fun j => logDeriv (fun z:ℂ => 1-z/(ρ j:ℂ)) z) := by
    simpa only [hterm] using hsf.neg
  have hNZ : H 0 z≠0 := by
    rw [← hEq]
    exact genusZeroProduct_ne_zero _ hsn z hfac
  have he := logDeriv_tprod_eq_tsum isOpen_univ (mem_univ z) hfac
    (fun j => by fun_prop) hslog hloc (genusZeroProduct_ne_zero _ hsn z hfac)
  rw [hEq] at he
  simp_rw [hterm] at he
  rw [tsum_neg] at he
  change deriv (H 0) z/H 0 z= -(∑'j,((ρ j:ℂ)-z)⁻¹) at he
  linear_combination he

lemma initial_h_reciprocal_power_sums (ρ:ℕ→ℝ) (hm:StrictMono ρ) (hp:∀j,0<ρ j)
    (hs:Summable (fun j => (ρ j)⁻¹))
    (hprod:∀z:ℂ,HasProd (fun j => 1-z/(ρ j:ℂ)) (H 0 z)) (n:ℕ) :
    HasSum (fun j => (ρ j)⁻¹^(n+1)) (((n+1:ℕ):ℝ)*(logKernelCoeff (n+1) 0).re) := by
  let S : ℂ→ℂ := fun z => ∑'j,((ρ j:ℂ)-z)⁻¹
  have he := initial_h_resolvent_germ ρ hm hp hs hprod
  have hcoef := positive_resolvent_hasSum_coeff ρ (ρ 0) (hp 0)
    (fun j => hm.monotone (Nat.zero_le j)) hs n
  have ha : H 0 0≠0 := by rw [H_zero,derivX_zero];exact one_ne_zero
  have hf : AnalyticAt ℂ (H 0) 0 := (H_differentiable 0).analyticAt 0
  have hEq : taylor S*taylor (H 0)= -PowerSeries.derivative (taylor (H 0)) := by
    have hmul : (fun z => S z*H 0 z)=ᶠ[𝓝 0] (fun z => -deriv (H 0) z) := by
      filter_upwards [he,(H_differentiable 0).continuous.continuousAt.eventually_ne ha] with z hz hzne
      change S z= -deriv (H 0) z/H 0 z at hz
      rw [hz,div_mul_cancel₀ _ hzne]
    have hS : AnalyticAt ℂ S 0 :=
      (hf.deriv.neg.div hf ha).congr he.symm
    have ht := taylor_congr hmul
    rw [taylor_mul hS hf] at ht
    have hneg : (fun z => -deriv (H 0) z)=fun z => (-1:ℂ)*deriv (H 0) z := by funext z;ring
    rw [hneg,taylor_const_mul,taylor_deriv] at ht
    simpa only [map_neg,map_one,neg_one_mul] using ht
  have hlog := logarithmic_taylor_identity (H 0) hf ha
  have hne : taylor (H 0)≠0 := by
    intro hn
    have hc := congrArg PowerSeries.constantCoeff hn
    exact ha (by simpa using hc)
  have ht : PowerSeries.derivative (taylor (fun z => Complex.log (H 0 0/H 0 z)))=taylor S :=
    mul_right_cancel₀ hne (hlog.trans hEq.symm)
  have hc := congrArg (PowerSeries.coeff n) ht
  simp only [PowerSeries.coeff_derivative,taylor_coeff] at hc
  rw [H_zero] at hc
  change logKernelCoeff (n+1) 0*(n+1:ℂ)=WP.coeff S n at hc
  rw [← hc] at hcoef
  have hr := Complex.hasSum_re hcoef
  convert hr using 1
  · ext j
    norm_cast
  · norm_num [Complex.mul_re,mul_comm]

end WP.V5.FoundationsInitialHProof
