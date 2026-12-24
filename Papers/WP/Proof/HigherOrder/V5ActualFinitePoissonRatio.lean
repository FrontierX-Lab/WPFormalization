import Papers.WP.Proof.HigherOrder.V5FinitePoissonModelGerm

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

/-- A fixed-order use of the existing actual Poisson family. The cutoff K is
fixed before the threshold, and the output compares the actual model germ to
the literal extractionQ; no comparison estimate is an input. -/
lemma actual_finite_poisson_first_ratio (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ r C H : ℝ, 0 < r ∧ 0 < C ∧ 0 < H ∧
      ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      ∀ F : ℂ → ℂ, AnalyticAt ℂ F 0 →
      ((fun t : ℝ => F t) =ᶠ[𝓝 0] (fun t => (finiteMarkedModelValue P g p K t:ℂ))) →
      ∀ k : ℕ, (k:ℝ)/(complexity g p:ℝ) ≤ r →
        |realCoeff F k/extractionQ g p k-(1+markedCoefficient P p 1 0/(complexity g p:ℝ))| ≤
          C*((k:ℝ)+1)/(complexity g p:ℝ)^2 := by
  obtain ⟨Cf,B,hCf,hB,Ω,_a,L,hΩ,hcover,hLa,hLr,hLb⟩ :=
    markedCoefficient_common_complex_gevrey_one P p hp
  have hLb2 : ∀ j z, z ∈ Ω → ‖L j z‖ ≤ Cf*B^j*(j.factorial:ℝ)^2 := by
    intro j z hz
    have hfac : (1:ℝ) ≤ (j.factorial:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr j.factorial_pos)
    calc
      _ ≤ Cf*B^j*(j.factorial:ℝ) :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hLb j z hz)
      _ ≤ Cf*B^j*(j.factorial:ℝ)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨S,Bc,Z,R,ν0,ρ,A,E,D,hR,hν0,_hν0R,hρ,_hA,hE,hD,hS,_hS0,_hSd,_hBc0,
    hStr,hAa,hAr,_hfa,_hfb,hcoefs,hcoe0,hboth⟩ :=
    actual_origin_poisson_normalized_model_data_of_parameter_data P p Ω L Cf B
      hΩ hcover hCf hB (fun j => (hLa j).2) (fun j Y hY => (hLr j Y hY).2) hLb2
  let f : ℕ → ℂ × ℂ → ℂ := fun j => originPoissonAmplitude P p j Bc L Z
  let T : ℂ → ℂ := normalizedPoissonFamilyCoefficient f 1
  have hTa : AnalyticAt ℂ T 0 := (hcoefs 1).1 0 (Metric.mem_ball_self hν0)
  have hT0 : T 0 = (markedCoefficient P p 1 0:ℂ) := hcoe0 1
  obtain ⟨rt,Ct,hrt,hCt,_hTat,hTaylor⟩ := WP.Analysis.V5.analytic_local_taylor_bound T hTa 1
  have hzero : normalizedPoissonFamilyCoefficient f 0 0 = 1 := by
    simpa only [markedCoefficient_zero,Complex.ofReal_one] using hcoe0 0
  have hzeroa : AnalyticAt ℂ (normalizedPoissonFamilyCoefficient f 0) 0 :=
    (hcoefs 0).1 0 (Metric.mem_ball_self hν0)
  have hne : ∀ᶠ z : ℂ in 𝓝 0, normalizedPoissonFamilyCoefficient f 0 z ≠ 0 :=
    hzeroa.continuousAt.eventually_ne (by rw [hzero];exact one_ne_zero)
  obtain ⟨rn,hrn,hnball⟩ := Metric.eventually_nhds_iff.mp hne
  let r : ℝ := min (ν0/2) (min rt (rn/2))
  let H : ℝ := max 2 (2*B*((K:ℝ)+1)^2)
  have hr : 0 < r := lt_min (half_pos hν0) (lt_min hrt (half_pos hrn))
  have hrν : r < ν0 := (min_le_left _ _).trans_lt (half_lt_self hν0)
  have hrt' : r ≤ rt := (min_le_right _ _).trans (min_le_left _ _)
  have hrn' : r < rn := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrn)
  have hH : 0 < H := (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
  refine ⟨r,4*E*D^2+Ct,H,hr,by positivity,hH,?_⟩
  intro g hg F hF hFr k hk
  let h : ℝ := complexity g p
  let ν : ℝ := (k:ℝ)/h
  have hh : 0 < h := hH.trans_le hg
  have hν : 0 ≤ ν := div_nonneg (Nat.cast_nonneg _) hh.le
  have hνnorm : ‖(ν:ℂ)‖ = ν := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hν]
  have hν0' : ν ≤ ν0 := hk.trans hrν.le
  have hνn : ‖(ν:ℂ)‖ < rn := by rw [hνnorm];exact hk.trans_lt hrn'
  have hzeroν : normalizedPoissonFamilyCoefficient f 0 (ν:ℂ) = 1 := by
    have hn := hnball (y := (ν:ℂ)) (by rwa [dist_zero_right])
    have hden : poissonFamilyCoefficient f 0 (ν:ℂ) ≠ 0 := by
      intro he
      apply hn
      simp only [normalizedPoissonFamilyCoefficient,he,div_zero]
    exact div_self hden
  have hLip : ‖T (ν:ℂ)-(markedCoefficient P p 1 0:ℂ)‖ ≤ Ct*ν := by
    have ht := hTaylor (ν:ℂ) (by rw [hνnorm];exact hk.trans hrt')
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
      mul_one,WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,hT0,hνnorm] using ht
  have h2 : (2:ℝ) ≤ h := (le_max_left _ _).trans hg
  have hw : 2*B*((K:ℝ)+1)^2 ≤ h := (le_max_right _ _).trans hg
  have he := (hboth g k K hh hν0').2 1 (by norm_num;linarith) hK hw
  change ‖WP.coeff (normalizedFiniteMarkedModel P g p S Bc L K) k /
      ((Real.pi*extractionQ g p k/markedModel g p 0:ℝ):ℂ)-
      ∑ n ∈ Finset.range 2,(h:ℂ)⁻¹^n*normalizedPoissonFamilyCoefficient f n (ν:ℂ)‖ ≤
      E*D^(1+1)*((1+1).factorial:ℝ)^2/h^(1+1) at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,one_mul,hzeroν] at he
  norm_num at he
  have hsmall : ‖(h:ℂ)⁻¹*(T (ν:ℂ)-(markedCoefficient P p 1 0:ℂ))‖ ≤ Ct*ν/h := by
    rw [norm_mul,norm_inv,Complex.norm_of_nonneg hh.le]
    have hm := mul_le_mul_of_nonneg_left hLip (inv_nonneg.mpr hh.le)
    convert! hm using 1;ring
  have herr : ‖WP.coeff (normalizedFiniteMarkedModel P g p S Bc L K) k /
      (Real.pi*extractionQ g p k/markedModel g p 0:ℂ)-
      (1+(markedCoefficient P p 1 0:ℂ)/(h:ℂ))‖ ≤ (4*E*D^2+Ct)*((k:ℝ)+1)/h^2 := by
    have ht := norm_add_le
      (WP.coeff (normalizedFiniteMarkedModel P g p S Bc L K) k /
        (Real.pi*extractionQ g p k/markedModel g p 0:ℂ)-(1+(h:ℂ)⁻¹*T (ν:ℂ)))
      ((h:ℂ)⁻¹*(T (ν:ℂ)-(markedCoefficient P p 1 0:ℂ)))
    have halg : WP.coeff (normalizedFiniteMarkedModel P g p S Bc L K) k /
        (Real.pi*extractionQ g p k/markedModel g p 0:ℂ)-
        (1+(markedCoefficient P p 1 0:ℂ)/(h:ℂ)) =
      (WP.coeff (normalizedFiniteMarkedModel P g p S Bc L K) k /
        (Real.pi*extractionQ g p k/markedModel g p 0:ℂ)-(1+(h:ℂ)⁻¹*T (ν:ℂ)))+
        (h:ℂ)⁻¹*(T (ν:ℂ)-(markedCoefficient P p 1 0:ℂ)) := by ring
    rw [halg]
    apply (ht.trans (add_le_add he hsmall)).trans
    have hb : 0 ≤ 4*E*D^2*(k:ℝ) := by positivity
    dsimp only [ν]
    field_simp
    nlinarith
  have hEq := actual_finite_poisson_model_germ P g p K hh S Bc L ρ hρ hS hStr hAa (by
    intro j t ht
    simpa only [Complex.ofReal_mul] using hAr j t ht) F hF hFr
  have hb := (Complex.abs_re_le_norm _).trans herr
  rw [Complex.sub_re,actual_finite_poisson_real_ratio P g p K k hh S Bc L F hEq] at hb
  simpa only [Complex.add_re,Complex.one_re,Complex.div_ofReal_re,Complex.ofReal_re] using hb

end WP.HigherOrder.V5
