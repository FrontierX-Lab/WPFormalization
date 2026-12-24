import Papers.WP.Proof.HigherOrder.V5ActualOriginFiniteModelFamily
import Papers.WP.Proof.HigherOrder.V5FiniteOriginCoefficientBound
import Papers.WP.Proof.Analysis.PositiveAnalyticEGF

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter PowerSeries
open scoped Topology

lemma real_coefficient_of_full_trace (F : ℂ → ℂ) (f : ℝ → ℝ)
    (hF : AnalyticAt ℂ F 0)
    (htrace : (fun x : ℝ => F (x:ℂ)) =ᶠ[𝓝 0] (fun x => (f x:ℂ))) (n : ℕ) :
    realCoeff F n = iteratedDeriv n f 0/(n.factorial:ℝ) := by
  have ht : (fun x : ℝ => (F (x:ℂ)).re) =ᶠ[𝓝 0] f := by
    filter_upwards [htrace] with x hx
    exact congrArg Complex.re hx
  have hd := (WP.Analysis.real_restriction_iteratedDeriv_germ F 0 hF n).self_of_nhds
  have he := ht.iteratedDeriv_eq n
  unfold realCoeff coeff
  rw [←Complex.ofReal_natCast,Complex.div_ofReal_re]
  simpa only [Complex.ofReal_zero] using congrArg (fun t : ℝ => t/(n.factorial:ℝ)) (hd.symm.trans he)

lemma actual_finite_model_small_index (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g : ℕ, H ≤ (complexity g p:ℝ) →
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
        ((fun u : ℝ => F u) =ᶠ[𝓝 0] (fun u => (finiteMarkedModelValue P g p K u:ℂ))) ∧
        ∀ k : ℕ, (k:ℝ) ≤ Real.rpow (complexity g p:ℝ) (1/4:ℝ) →
          |(k.factorial:ℝ)*realCoeff F k/((markedModel g p 0/Real.pi)*(2*(complexity g p:ℝ))^k)-
            (1+((iteratedDeriv 2 extractionS 0/2/4)*(k:ℝ)*((k:ℝ)-1)+
              (deriv (extractionB p) 0/2)*(k:ℝ)+markedCoefficient P p 1 0)/(complexity g p:ℝ))| ≤
              C*((k:ℝ)+1)^4/(complexity g p:ℝ)^2 := by
  obtain ⟨S,A,r,Cf,Bf,hr,hrx,hCf,hBf,hS,hS0,hSd,hA,hAb,hA00,hA10,hSt,hAt,hmodel⟩ :=
    actual_origin_finite_model_family P p hp
  have hzero : (0:ℂ) ∈ Metric.closedBall 0 r := by simp [hr.le]
  have hs2 := real_coefficient_of_full_trace S extractionS (hS 0 hzero) hSt 2
  have hd1 := real_coefficient_of_full_trace (A 0) (extractionB p) (hA 0 0 hzero) hAt 1
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_one,Nat.cast_ofNat,mul_one,
    iteratedDeriv_one] at hs2 hd1
  obtain ⟨C,H,hC,hH,hbound⟩ := finite_origin_coefficient_bound S A r Cf Bf hr hCf hBf
    hS hS0 hSd hA hAb hA00 K hK
  refine ⟨C,H,hC,hH,?_⟩
  intro g hg
  let h : ℝ := complexity g p
  have hh : 0 < h := hH.trans_le hg
  have hs : Stable g p := by
    have hn : 0 < complexity g p := by
      have hh' : 0 < (complexity g p:ℝ) := hh
      exact_mod_cast hh'
    unfold Stable complexity at *
    omega
  let c : ℝ := markedModel g p 0/Real.pi
  have hc : c ≠ 0 := div_ne_zero
    (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩).ne' Real.pi_ne_zero
  let F : ℂ → ℂ := fun z => (c:ℂ)*phaseFamilyModel S A h K z
  refine ⟨F,?_,?_,?_⟩
  · simpa only [F,c,h,Complex.ofReal_div] using (hmodel g K).1 0 hzero
  · simpa only [F,c,h,Complex.ofReal_div] using (hmodel g K).2
  intro k hk
  have hb := (Complex.abs_re_le_norm _).trans (hbound h hg k hk)
  have hscale : realCoeff F k = c*realCoeff (phaseFamilyModel S A h K) k := by
    unfold realCoeff F
    rw [WP.Analysis.coeff_const_mul]
    simp
  have hn : (k.factorial:ℂ)/(((2*h:ℝ):ℂ)^k) = (((k.factorial:ℝ)/(2*h)^k:ℝ):ℂ) := by
    push_cast
    rfl
  rw [hn,Complex.sub_re,Complex.re_ofReal_mul] at hb
  simp [hA10,Complex.mul_re,Complex.mul_im] at hb
  change |(k.factorial:ℝ)/(2*h)^k*realCoeff (phaseFamilyModel S A h K) k-
    (1+((realCoeff S 2/4)*(k:ℝ)*((k:ℝ)-1)+(realCoeff (A 0) 1/2)*(k:ℝ)+
      markedCoefficient P p 1 0)/h)| ≤ C*((k:ℝ)+1)^4/h^2 at hb
  rw [hs2,hd1] at hb
  change |(k.factorial:ℝ)*realCoeff F k/(c*(2*h)^k)-_| ≤ _
  rw [hscale]
  have he : (k.factorial:ℝ)*(c*realCoeff (phaseFamilyModel S A h K) k)/(c*(2*h)^k) =
      (k.factorial:ℝ)/(2*h)^k*realCoeff (phaseFamilyModel S A h K) k := by
    field_simp [hc]
  rw [he]
  simpa only [div_one] using hb

end WP.HigherOrder.V5
