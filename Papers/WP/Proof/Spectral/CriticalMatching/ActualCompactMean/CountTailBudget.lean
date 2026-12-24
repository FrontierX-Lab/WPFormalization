import Papers.WP.Proof.Spectral.CriticalMatching.ActualCompactMean.TruncatedMean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace WP.V5.Stage1.ActualCompactMean
open Set Filter MeasureTheory
open scoped _root_.Topology

/-- Pointwise honest L1 budget; no second moment of the spectral count is
assumed. Integer thresholds are inclusive in the complementary prefix. -/
lemma nat_tail_L1_budget (a b K M:ℕ)(hKM:2*K≤M) :
    (if M<a then (a:ℝ) else 0) ≤
      2*|(a:ℝ)-(b:ℝ)|+2*(if K<b then (b:ℝ) else 0):=by
  by_cases ha:M<a
  · rw [ite_eq_left ha]
    by_cases hb:K<b
    · rw [ite_eq_left hb]
      have h:=le_abs_self ((a:ℝ)-(b:ℝ))
      have hb0:0≤(b:ℝ):=by positivity
      nlinarith [abs_nonneg ((a:ℝ)-(b:ℝ))]
    · rw [ite_eq_right hb,mul_zero,add_zero]
      have hb':(b:ℝ)≤K:=by exact_mod_cast le_of_not_gt hb
      have hm':2*(K:ℝ)≤M:=by exact_mod_cast hKM
      have ha':(M:ℝ)<a:=by exact_mod_cast ha
      nlinarith [le_abs_self ((a:ℝ)-(b:ℝ))]
  · rw [ite_eq_right ha]
    positivity

/-- Asymptotic L1 matching transfers true model count tails to actual count
 tails on varying spaces. This is consumed with the already-proved matching
 and physical model UI, never postulated on a WP source. -/
theorem nat_count_tail_transfer {Ω:ℕ→Type u}[∀n,MeasurableSpace (Ω n)]
    (μ:(n:ℕ)→Measure (Ω n))(N Z:(n:ℕ)→Ω n→ℕ)
    (hN:∀n,Measurable (N n))(hZ:∀n,Measurable (Z n))
    (hIN:∀ᶠn in atTop,Integrable (fun x=>(N n x:ℝ)) (μ n))
    (hIZ:∀ᶠn in atTop,Integrable (fun x=>(Z n x:ℝ)) (μ n))
    (hL1:Tendsto (fun n=>∫x,|(N n x:ℝ)-(Z n x:ℝ)| ∂μ n) atTop (𝓝 0))
    (hTail:∀ε:ℝ,0<ε→∃K0:ℕ,∀K:ℕ,K0≤K→∀ᶠn in atTop,
      (∫x,if K<Z n x then (Z n x:ℝ) else 0 ∂μ n)≤ε) :
    ∀ε:ℝ,0<ε→∃M0:ℕ,∀M:ℕ,M0≤M→∀ᶠn in atTop,
      (∫x,if M<N n x then (N n x:ℝ) else 0 ∂μ n)≤ε:=by
  intro ε hε
  obtain ⟨K,hK⟩:=hTail (ε/4) (by positivity)
  refine ⟨2*K,?_⟩
  intro M hM
  have hsmall:∀ᶠn in atTop,(∫x,|(N n x:ℝ)-(Z n x:ℝ)| ∂μ n)<ε/4:=
    hL1.eventually_lt_const (by positivity)
  filter_upwards [hIN,hIZ,hK K le_rfl,hsmall] with n hin hiz htail hl1
  have hiN:Integrable (fun x=>if M<N n x then (N n x:ℝ) else 0) (μ n):=
    by
      apply (hin.indicator (s:={x|M<N n x}) (measurableSet_lt measurable_const (hN n))).congr
      exact Eventually.of_forall (fun x=>by
        dsimp only
        by_cases hx:M<N n x
        · rw [Set.indicator_of_mem (show x∈{y|M<N n y} from hx),ite_eq_left hx]
        · rw [Set.indicator_of_notMem (show x∉{y|M<N n y} from hx),ite_eq_right hx])
  have hiZ:Integrable (fun x=>if K<Z n x then (Z n x:ℝ) else 0) (μ n):=
    by
      apply (hiz.indicator (s:={x|K<Z n x}) (measurableSet_lt measurable_const (hZ n))).congr
      exact Eventually.of_forall (fun x=>by
        dsimp only
        by_cases hx:K<Z n x
        · rw [Set.indicator_of_mem (show x∈{y|K<Z n y} from hx),ite_eq_left hx]
        · rw [Set.indicator_of_notMem (show x∉{y|K<Z n y} from hx),ite_eq_right hx])
  have hd:Integrable (fun x=>|(N n x:ℝ)-(Z n x:ℝ)|) (μ n):=(hin.sub hiz).abs
  have hb:(∫x,if M<N n x then (N n x:ℝ) else 0 ∂μ n)≤
      2*(∫x,|(N n x:ℝ)-(Z n x:ℝ)| ∂μ n)+
        2*(∫x,if K<Z n x then (Z n x:ℝ) else 0 ∂μ n):=by
    calc
      _ ≤ ∫x,2*|(N n x:ℝ)-(Z n x:ℝ)|+2*(if K<Z n x then (Z n x:ℝ) else 0) ∂μ n:=
        integral_mono hiN ((hd.const_mul 2).add (hiZ.const_mul 2))
          (fun x=>nat_tail_L1_budget (N n x) (Z n x) K M hM)
      _ = _:=by rw [integral_add (hd.const_mul 2) (hiZ.const_mul 2),integral_const_mul,integral_const_mul]
  linarith

lemma real_test_tail_le_count_tail (y C:ℝ)(N K M:ℕ)(hC:0≤C)
    (hbound:|y|≤C*(N:ℝ))(hKM:C*(K:ℝ)≤M) :
    (if (M:ℝ) < |y| then |y| else 0)≤C*(if K<N then (N:ℝ) else 0):=by
  by_cases hy:(M:ℝ) < |y|
  · have hKN:K<N:=by
      by_contra hn
      have hn':(N:ℝ)≤K:=by exact_mod_cast le_of_not_gt hn
      have hm:=mul_le_mul_of_nonneg_left hn' hC
      linarith
    rw [ite_eq_left hy,ite_eq_left hKN]
    exact hbound
  · rw [ite_eq_right hy]
    positivity

/-- Compact-test tails are controlled by the genuine finite-prefix count;
this loses no constant or atom at zero. -/
theorem scalar_tail_of_nat_count_tail {Ω:ℕ→Type u}[∀n,MeasurableSpace (Ω n)]
    (μ:(n:ℕ)→Measure (Ω n))(Y:(n:ℕ)→Ω n→ℝ)(N:(n:ℕ)→Ω n→ℕ)
    (hN:∀n,Measurable (N n))(hIN:∀ᶠn in atTop,Integrable (fun x=>(N n x:ℝ)) (μ n))
    (C:ℝ)(hC:0≤C)(hbound:∀n x,|Y n x|≤C*(N n x:ℝ))
    (hTail:∀ε:ℝ,0<ε→∃K0:ℕ,∀K:ℕ,K0≤K→∀ᶠn in atTop,
      (∫x,if K<N n x then (N n x:ℝ) else 0 ∂μ n)≤ε) :
    ∀ε:ℝ,0<ε→∃M0:ℕ,∀M:ℕ,M0≤M→∀ᶠn in atTop,
      (∫x,if (M:ℝ) < |Y n x| then |Y n x| else 0 ∂μ n)≤ε:=by
  intro ε hε
  have hd:0<C+1:=by linarith
  obtain ⟨K,hK⟩:=hTail (ε/(C+1)) (div_pos hε hd)
  obtain ⟨M0,hM0⟩:=exists_nat_ge (C*(K:ℝ))
  refine ⟨M0,?_⟩
  intro M hM
  have hKM:C*(K:ℝ)≤M:=hM0.trans (by exact_mod_cast hM)
  filter_upwards [hIN,hK K le_rfl] with n hin htail
  have hi:Integrable (fun x=>if K<N n x then (N n x:ℝ) else 0) (μ n):=by
    apply (hin.indicator (s:={x|K<N n x}) (measurableSet_lt measurable_const (hN n))).congr
    exact Eventually.of_forall (fun x=>by
        dsimp only
        by_cases hx:K<N n x
        · rw [Set.indicator_of_mem (show x∈{y|K<N n y} from hx),ite_eq_left hx]
        · rw [Set.indicator_of_notMem (show x∉{y|K<N n y} from hx),ite_eq_right hx])
  have hb:(∫x,if (M:ℝ) < |Y n x| then |Y n x| else 0 ∂μ n)≤
      C*(∫x,if K<N n x then (N n x:ℝ) else 0 ∂μ n):=by
    calc
      _ ≤ ∫x,C*(if K<N n x then (N n x:ℝ) else 0) ∂μ n:=
        integral_mono_of_nonneg (Eventually.of_forall (fun x=>by positivity)) (hi.const_mul C)
          (Eventually.of_forall (fun x=>real_test_tail_le_count_tail (Y n x) C (N n x) K M hC (hbound n x) hKM))
      _ = _:=integral_const_mul _ _
  have he:C*(ε/(C+1))≤ε:=by
    rw [←mul_div_assoc,div_le_iff₀ hd]
    nlinarith
  exact hb.trans ((mul_le_mul_of_nonneg_left htail hC).trans he)

end WP.V5.Stage1.ActualCompactMean
