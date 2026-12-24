import Papers.WP.Proof.HigherOrder.V5FixedMorseExtraction
import Papers.WP.Proof.Volumes.CompactGivenModelData
import Papers.WP.Proof.Volumes.CompactModelIntegrability

/-! The original compact analytic tube, amplitudes and centered finite model
have G1 bounds under the linear source budget. Geometric phase and physical
normalization data are the original proved data. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace WP.Analysis.V5
lemma compact_axis_composition_gevrey_one_family (K:Set ℂ) (hK:IsCompact K)
    (a y:ℂ × ℂ → ℂ) (Ω:Set ℂ) (hΩ:IsOpen Ω) (f:ℕ → ℂ → ℂ) (C B:ℝ)
    (_hC:0 ≤ C) (_hB:0 ≤ B)
    (ha:∀x ∈ K,AnalyticAt ℂ a (x,0)) (hy:∀x ∈ K,AnalyticAt ℂ y (x,0))
    (ha0:∀x ∈ K,a (x,0)=1) (hy0:∀x ∈ K,y (x,0) ∈ Ω)
    (hf:∀j,AnalyticOnNhd ℂ (f j) Ω)
    (hbound:∀j z,z ∈ Ω → ‖f j z‖ ≤ C*B^j*(j.factorial:ℝ)):
    ∃U:Set ℂ,IsOpen U ∧ K⊆U ∧ ∃r:ℝ,0<r ∧
      (∀j,AnalyticOnNhd ℂ (fun p:ℂ × ℂ=>a p*f j (y p)) (U ×ˢ Metric.ball 0 r)) ∧
      ∀j x,x ∈ U → ∀u:ℂ,‖u‖<r → ‖a (x,u)*f j (y (x,u))‖ ≤ 2*C*B^j*(j.factorial:ℝ) := by
  have hloc(x:ℂ)(hx:x ∈ K):∀ᶠz:ℂ × ℂ in 𝓝 (x,0),
      AnalyticAt ℂ a z ∧ AnalyticAt ℂ y z ∧ y z ∈ Ω ∧ ‖a z‖ ≤ 2 := by
    have hnorm0:‖a (x,0)‖<(2:ℝ):=by rw[ha0 x hx];norm_num
    have hab:∀ᶠz:ℂ × ℂ in 𝓝 (x,0),‖a z‖<2:=
      (ha x hx).continuousAt.norm.tendsto.eventually (eventually_lt_nhds hnorm0)
    have hym:∀ᶠz:ℂ × ℂ in 𝓝 (x,0),y z ∈ Ω:=
      (hy x hx).continuousAt.eventually (hΩ.mem_nhds (hy0 x hx))
    filter_upwards[(ha x hx).eventually_analyticAt,(hy x hx).eventually_analyticAt,hym,hab]
      with z h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4.le⟩
  obtain ⟨U,hU,hKU,r,hr,hprop⟩:=compact_axis_uniform_neighborhood K hK
    (fun z=>AnalyticAt ℂ a z ∧ AnalyticAt ℂ y z ∧ y z ∈ Ω ∧ ‖a z‖ ≤ 2) hloc
  refine ⟨U,hU,hKU,r,hr,?_,?_⟩
  · intro j z hz
    have ht:=hprop z.1 hz.1 z.2 (by simpa only[Metric.mem_ball,dist_zero_right] using hz.2)
    exact ht.1.mul ((hf j (y z) ht.2.2.1).comp (f:=y) ht.2.1)
  · intro j x hx u hu
    have ht:=hprop x hx u hu
    rw[norm_mul]
    calc _ ≤ 2*(C*B^j*(j.factorial:ℝ)) :=
          mul_le_mul ht.2.2.2 (hbound j (y (x,u)) ht.2.2.1) (norm_nonneg _) (by norm_num)
         _ = _ := by ring

lemma compact_premorse_family_gevrey_one (P:PsiTheory)(p:ℕ)
    (a b:ℝ)(ha:0<a)(_hab:a≤b)(hbc:b<xCritical)(L Bc:ℂ→ℂ)
    (hL:∀x∈Icc a b,AnalyticAt ℂ L (x:ℂ))
    (hBc:∀x∈Ico (0:ℝ) xCritical,AnalyticAt ℂ Bc (x:ℂ) ∧ Bc (x:ℂ)=(extractionB p x:ℂ))
    (Ωf:Set ℂ)(f:ℕ→ℂ→ℂ)(C₀ B:ℝ)(hΩf:IsOpen Ωf)
    (hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ωf)(hC₀:0<C₀)(hB:0<B)
    (hFa:∀j,AnalyticOnNhd ℂ (f j) Ωf)
    (_hfr:∀j Y,Y∈Icc (0:ℝ) y₀→f j (Y:ℂ)=(HigherOrder.markedCoefficient P p j Y:ℂ))
    (hfb:∀j z,z∈Ωf→‖f j z‖≤C₀*B^j*(j.factorial:ℝ)):
    ∃(U:Set ℂ)(r C:ℝ),IsOpen U ∧ (∀x∈Icc a b,(x:ℂ)∈U) ∧ 0<r ∧ 0<C ∧
      (∀j,AnalyticOnNhd ℂ (compactPremorseAmplitude P Bc L f j) (U ×ˢ Metric.ball 0 r)) ∧
      ∀x∈U,∀u:ℂ,‖u‖<r→‖compactModelPoint L (x,u)‖<xCritical ∧
        ∀j,‖compactPremorseAmplitude P Bc L f j (x,u)‖≤C*B^j*(j.factorial:ℝ):=by
  let K:Set ℂ:=(fun x:ℝ=>(x:ℂ)) '' Icc a b
  have hK:IsCompact K:=isCompact_Icc.image Complex.continuous_ofReal
  let A:ℂ × ℂ → ℂ:=fun z=>Bc (compactModelPoint L z)/Bc z.1
  let Y:ℂ × ℂ → ℂ:=fun z=>PositiveConvolution.planarInverse P (compactModelPoint L z)
  have hpoint(x:ℝ)(hx:x ∈ Icc a b):x ∈ Ico (0:ℝ) xCritical:=⟨(ha.trans_le hx.1).le,hx.2.trans_lt hbc⟩
  have hAn(x:ℂ)(hx:x ∈ K):AnalyticAt ℂ A (x,0) ∧ A (x,0)=1 := by
    rcases hx with ⟨t,ht,rfl⟩
    have htI:=hpoint t ht
    have hBct:AnalyticAt ℂ Bc (t:ℂ):=(hBc t htI).1
    have hBcn:Bc (t:ℂ)≠0:=by rw[(hBc t htI).2];exact_mod_cast (extractionB_pos_interior p t htI).ne'
    have harg:=compactModelPoint_analyticAt L (t:ℂ) (hL t ht)
    constructor
    · exact (hBct.comp_of_eq harg (compactModelPoint_axis L (t:ℂ))).div
        (hBct.comp (f:=fun z:ℂ × ℂ=>z.1) analyticAt_fst) hBcn
    · dsimp only[A]
      rw[compactModelPoint_axis,div_self hBcn]
  have hYn(x:ℂ)(hx:x ∈ K):AnalyticAt ℂ Y (x,0) ∧ Y (x,0) ∈ Ωf := by
    rcases hx with ⟨t,ht,rfl⟩
    have htI:=hpoint t ht
    have htN:‖(t:ℂ)‖<xCritical:=by rw[Complex.norm_of_nonneg htI.1];exact htI.2
    have harg:=compactModelPoint_analyticAt L (t:ℂ) (hL t ht)
    constructor
    · exact (PositiveConvolution.planarInverse_analyticAt P (t:ℂ) htN).comp_of_eq harg
        (compactModelPoint_axis L (t:ℂ))
    · dsimp only[Y]
      rw[compactModelPoint_axis,PositiveConvolution.planarInverse_ofReal P t htI]
      have hy:inverseY t ∈ Ico (0:ℝ) y₀:=(inverseY_branch t htI).1
      exact hcover _ ⟨hy.1,hy.2.le⟩
  obtain ⟨U,hU,hKU,r,hr,hAf,hAb⟩:=compact_axis_composition_gevrey_one_family K hK A Y Ωf hΩf f C₀ B
    hC₀.le hB.le (fun x hx=>(hAn x hx).1) (fun x hx=>(hYn x hx).1)
    (fun x hx=>(hAn x hx).2) (fun x hx=>(hYn x hx).2) hFa hfb
  have hdisk:∀x ∈ K,∀ᶠz:ℂ × ℂ in 𝓝 (x,0),‖compactModelPoint L z‖<xCritical := by
    rintro x ⟨t,ht,rfl⟩
    have htI:=hpoint t ht
    have hn:‖compactModelPoint L ((t:ℂ),0)‖<xCritical := by
      rw[compactModelPoint_axis,Complex.norm_of_nonneg htI.1];exact htI.2
    exact (compactModelPoint_analyticAt L (t:ℂ) (hL t ht)).continuousAt.norm.tendsto.eventually
      (eventually_lt_nhds hn)
  obtain ⟨V,hV,hKV,s,hs,hdisks⟩:=compact_axis_uniform_neighborhood K hK
    (fun z=>‖compactModelPoint L z‖<xCritical) hdisk
  refine ⟨U∩V,min r s,2*C₀,hU.inter hV,(fun x hx=>⟨hKU ⟨x,hx,rfl⟩,hKV ⟨x,hx,rfl⟩⟩),lt_min hr hs,
    by positivity,?_,?_⟩
  · intro j z hz
    exact hAf j z ⟨hz.1.1,Metric.mem_ball.mpr (by
      have hu:‖z.2‖< min r s:=by simpa only[Metric.mem_ball,dist_zero_right] using hz.2
      simpa only[dist_zero_right] using hu.trans_le (min_le_left _ _))⟩
  · intro x hx u hu
    exact ⟨hdisks x hx.2 u (hu.trans_le (min_le_right _ _)),
      fun j=>hAb j x hx.1 u (hu.trans_le (min_le_left _ _))⟩

lemma compact_model_uniform_gevrey_one_data (P:PsiTheory)(p:ℕ)
    (a b:ℝ)(ha:0<a)(hab:a≤b)(hbc:b<xCritical)
    (Ωf:Set ℂ)(f:ℕ→ℂ→ℂ)(C₀ B:ℝ)(hΩf:IsOpen Ωf)
    (hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ωf)(hC₀:0<C₀)(hB:0<B)
    (hFa:∀j,AnalyticOnNhd ℂ (f j) Ωf)
    (hfr:∀j Y,Y∈Icc (0:ℝ) y₀→f j (Y:ℂ)=(HigherOrder.markedCoefficient P p j Y:ℂ))
    (hfb:∀j z,z∈Ωf→‖f j z‖≤C₀*B^j*(j.factorial:ℝ)):
    ∃(S l Bc:ℂ→ℂ)(Ω:Set ℂ)(r C:ℝ),IsOpen Ω ∧
      (∀x∈Icc a b,(x:ℂ)∈Ω) ∧ 0<r ∧ 0<C ∧
      (∀x∈Icc a b,AnalyticAt ℂ S (x:ℂ) ∧ AnalyticAt ℂ l (x:ℂ) ∧
        (∀ᶠt:ℝ in 𝓝 x,S (t:ℂ)=(extractionS t:ℂ)) ∧
        complexEuler S (x:ℂ)=(WP.Psi x:ℂ) ∧
        ((complexEuler^[2]) S) (x:ℂ)=(WP.euler WP.Psi x:ℂ) ∧
        l (x:ℂ)=((Real.sqrt (WP.euler WP.Psi x))⁻¹:ℝ) ∧
        ∀ᶠq:ℂ in 𝓝 (x:ℂ),(l q)^2*((complexEuler^[2]) S) q=1) ∧
      (∀x∈Ico (0:ℝ) xCritical,AnalyticAt ℂ Bc (x:ℂ) ∧ Bc (x:ℂ)=(extractionB p x:ℂ)) ∧
      (∀j,AnalyticOnNhd ℂ (compactPremorseAmplitude P Bc l f j) (Ω ×ˢ Metric.ball 0 r)) ∧
      ∀x∈Ω,∀u:ℂ,‖u‖<r→AnalyticAt ℂ (centeredExponentialPhase S l) (x,u) ∧
        ‖centeredExponentialPhase S l (x,u)‖≤‖u‖^2 ∧
        ‖compactModelPoint l (x,u)‖<xCritical ∧
        ∀j,‖compactPremorseAmplitude P Bc l f j (x,u)‖≤C*B^j*(j.factorial:ℝ):=by
  obtain ⟨S,l,U,rU,hU,hcoverU,hposU,hData,hPhase⟩:=actual_compact_phase_uniform_bound a b ha hab hbc
  obtain ⟨Bc,hBc0,hBc⟩:=extractionB_complex_extension P p
  obtain ⟨V,rV,C,hV,hcoverV,hrV,hC,hAf,hAb⟩:=
    compact_premorse_family_gevrey_one P p a b ha hab hbc l Bc
      (fun x hx=>(hData x hx).2.1) hBc Ωf f C₀ B hΩf hcover hC₀ hB hFa hfr hfb
  refine ⟨S,l,Bc,U∩V,min rU rV,C,hU.inter hV,
    (fun x hx=>⟨hcoverU x hx,hcoverV x hx⟩),lt_min hposU hrV,hC,hData,hBc,?_,?_⟩
  · intro j z hz
    apply hAf j z
    refine ⟨hz.1.2,?_⟩
    rw[Metric.mem_ball,dist_zero_right]
    have hz2:‖z.2‖< min rU rV:=by simpa only[Metric.mem_ball,dist_zero_right] using hz.2
    exact hz2.trans_le (min_le_right _ _)
  · intro x hx u hu
    have h1:=hPhase x hx.1 u (hu.trans_le (min_le_left _ _))
    have h2:=hAb x hx.2 u (hu.trans_le (min_le_right _ _))
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩

lemma compact_given_family_uniform_gevrey_one_data (P : PsiTheory) (p : ℕ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b < xCritical)
    (S l Bc : ℂ → ℂ)
    (hS : ∀ x ∈ Icc a b, AnalyticAt ℂ S (x : ℂ))
    (hl : ∀ x ∈ Icc a b, AnalyticAt ℂ l (x : ℂ))
    (hunit : ∀ x ∈ Icc a b, ∀ᶠ q : ℂ in 𝓝 (x : ℂ), (l q)^2 * ((complexEuler^[2]) S) q = 1)
    (hBc : ∀ x ∈ Ico (0 : ℝ) xCritical, AnalyticAt ℂ Bc (x : ℂ) ∧ Bc (x : ℂ) = (extractionB p x : ℂ))
    (Ωf : Set ℂ) (f : ℕ → ℂ → ℂ) (C0 B : ℝ) (hΩf : IsOpen Ωf)
    (hcover : ∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ωf) (hC0 : 0 < C0) (hB : 0 < B)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ωf)
    (hfr : ∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → f j (Y : ℂ) = (HigherOrder.markedCoefficient P p j Y : ℂ))
    (hfb : ∀ j z, z ∈ Ωf → ‖f j z‖ ≤ C0 * B^j * (j.factorial : ℝ)) :
    ∃ (Ω : Set ℂ) (r C : ℝ), IsOpen Ω ∧ (∀ x ∈ Icc a b, (x : ℂ) ∈ Ω) ∧
      0 < r ∧ 0 < C ∧
      (∀ j, AnalyticOnNhd ℂ (compactPremorseAmplitude P Bc l f j) (Ω ×ˢ Metric.ball 0 r)) ∧
      ∀ x ∈ Ω, ∀ u : ℂ, ‖u‖ < r →
        AnalyticAt ℂ (centeredExponentialPhase S l) (x,u) ∧
        ‖centeredExponentialPhase S l (x,u)‖ ≤ ‖u‖^2 ∧
        ‖compactModelPoint l (x,u)‖ < xCritical ∧
        ∀ j, ‖compactPremorseAmplitude P Bc l f j (x,u)‖ ≤ C * B^j * (j.factorial : ℝ) := by
  let K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hF : ∀ x ∈ K, AnalyticAt ℂ (centeredExponentialPhase S l) (x,0) := by
    rintro x ⟨t,ht,rfl⟩
    exact centeredExponentialPhase_analyticAt S l t (hS t ht) (hl t ht)
  have hj : ∀ x ∈ K, ∀ᶠ q : ℂ in 𝓝 x, centeredExponentialPhase S l (q,0) = 0 ∧
      deriv (fun u : ℂ => centeredExponentialPhase S l (q,u)) 0 = 0 ∧
      iteratedDeriv 2 (fun u : ℂ => centeredExponentialPhase S l (q,u)) 0 = -1 := by
    rintro x ⟨t,ht,rfl⟩
    filter_upwards [(hS t ht).eventually_analyticAt,hunit t ht] with q hq hu
    exact ⟨by simp [centeredExponentialPhase,centeredExponentialSlice],
      (centeredExponentialSlice_jets S q (Complex.I*l q) hq).2.1,
      centeredExponentialPhase_second S l q hq hu⟩
  obtain ⟨U,hU,hKU,rU,hrU,hPhase⟩ := compact_normalized_phase_quadratic_bound K hK
    (centeredExponentialPhase S l) hF hj
  obtain ⟨V,rV,C,hV,hKV,hrV,hC,hAf,hAb⟩ :=
    compact_premorse_family_gevrey_one P p a b ha hab hbc l Bc hl hBc
      Ωf f C0 B hΩf hcover hC0 hB hf hfr hfb
  refine ⟨U ∩ V,min rU rV,C,hU.inter hV,
    (fun x hx => ⟨hKU ⟨x,hx,rfl⟩,hKV x hx⟩),lt_min hrU hrV,hC,?_,?_⟩
  · intro j z hz
    apply hAf j z
    refine ⟨hz.1.2,?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact (show ‖z.2‖ < min rU rV from by simpa only [Metric.mem_ball,dist_zero_right] using hz.2).trans_le (min_le_right _ _)
  · intro x hx u hu
    have h1 := hPhase x hx.1 u (hu.trans_le (min_le_left _ _))
    have h2 := hAb x hx.2 u (hu.trans_le (min_le_right _ _))
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩

lemma compact_centered_finite_model_gevrey_one_growth (P:PsiTheory)(Bc S l:ℂ→ℂ)(f:ℕ→ℂ→ℂ)
    (x:ℂ)(r C B h:ℝ)(J:ℕ)(_hr:0<r)(hC:0≤C)(hB:0<B)(hh:0<h)
    (hphase:∀u:ℂ,‖u‖<r→AnalyticAt ℂ (centeredExponentialPhase S l) (x,u) ∧
      ‖centeredExponentialPhase S l (x,u)‖≤‖u‖^2)
    (hamp:∀j u,‖u‖<r→AnalyticAt ℂ (compactPremorseAmplitude P Bc l f j) (x,u) ∧
      ‖compactPremorseAmplitude P Bc l f j (x,u)‖≤C*B^j*(j.factorial:ℝ))
    (hbudget:B*((J:ℝ)+1)/h≤1/2)
    (hbase:1/2≤‖HigherOrder.finiteMarkedFactor f h J (PositiveConvolution.planarInverse P x)‖):
    AnalyticOnNhd ℂ (compactCenteredFiniteModel P Bc S l f h J x)
      (Metric.ball 0 (r*Real.sqrt h)) ∧
      ∀w:ℂ,‖w‖<r*Real.sqrt h→
        ‖compactCenteredFiniteModel P Bc S l f h J x w‖≤4*C*Real.exp (‖w‖^2):=by
  have hs:0<Real.sqrt h:=Real.sqrt_pos.mpr hh
  have hu(w:ℂ):‖-Complex.I*w/(Real.sqrt h:ℂ)‖=‖w‖/Real.sqrt h:=by
    simp only[norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg h)]
  have hurn(w:ℂ)(hw:‖w‖<r*Real.sqrt h):‖-Complex.I*w/(Real.sqrt h:ℂ)‖<r:=by
    rw[hu]
    exact (div_lt_iff₀ hs).mpr hw
  have harg(w:ℂ):AnalyticAt ℂ (fun w:ℂ=>(x,-Complex.I*w/(Real.sqrt h:ℂ))) w:=by fun_prop
  constructor
  · intro w hw
    have hw':‖w‖<r*Real.sqrt h:=by simpa only[Metric.mem_ball,dist_zero_right] using hw
    unfold compactCenteredFiniteModel
    apply AnalyticAt.div_const
    apply AnalyticAt.mul
    · exact (analyticAt_const.mul ((hphase _ (hurn w hw')).1.comp (f:=fun w:ℂ=>(x,-Complex.I*w/(Real.sqrt h:ℂ))) (harg w))).cexp
    · apply Finset.analyticAt_fun_sum
      intro j hj
      exact ((hamp j _ (hurn w hw')).1.comp (f:=fun w:ℂ=>(x,-Complex.I*w/(Real.sqrt h:ℂ))) (harg w)).div_const
  · intro w hw
    have hwu:=hurn w hw
    have hsum := finiteMorseAmplitude_gevrey_one_norm_bound
      (fun j _ => compactPremorseAmplitude P Bc l f j (x,-Complex.I*w/(Real.sqrt h:ℂ)))
      C B h J 0 hC hB.le hh (fun j _ => (hamp j _ hwu).2) hbudget
    change ‖∑j∈Finset.range (J+1),compactPremorseAmplitude P Bc l f j
      (x,-Complex.I*w/(Real.sqrt h:ℂ))/(h:ℂ)^j‖ ≤ 2*C at hsum
    have hex:‖Complex.exp ((h:ℂ)*centeredExponentialPhase S l (x,-Complex.I*w/(Real.sqrt h:ℂ)))‖≤Real.exp (‖w‖^2):=by
      apply (Complex.norm_exp_le_exp_norm _).trans
      apply Real.exp_le_exp.mpr
      rw[norm_mul,Complex.norm_of_nonneg hh.le]
      have ht:=mul_le_mul_of_nonneg_left (hphase _ hwu).2 hh.le
      rw[hu,div_pow,Real.sq_sqrt hh.le] at ht
      exact ht.trans_eq (by field_simp)
    unfold compactCenteredFiniteModel
    rw[norm_div,norm_mul]
    apply (div_le_div_of_nonneg_right
      (mul_le_mul hex hsum (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)).trans
    have hhalf:(0:ℝ)<1/2:=by norm_num
    have he:=div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos (‖w‖^2)).le (by positivity:0≤2*C)) hhalf hbase
    exact he.trans_eq (by ring)

lemma compact_finite_model_axis_gevrey_one_integrable (P : PsiTheory) (Bc S l : ℂ → ℂ)
    (f : ℕ → ℂ → ℂ) (x : ℂ) (r C B h T : ℝ) (J : ℕ)
    (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 < B) (hh : 0 < h)
    (hTR : T < r * Real.sqrt h)
    (hphase : ∀ u : ℂ, ‖u‖ < r → AnalyticAt ℂ (centeredExponentialPhase S l) (x,u) ∧
      ‖centeredExponentialPhase S l (x,u)‖ ≤ ‖u‖^2)
    (hamp : ∀ j u, ‖u‖ < r → AnalyticAt ℂ (compactPremorseAmplitude P Bc l f j) (x,u) ∧
      ‖compactPremorseAmplitude P Bc l f j (x,u)‖ ≤ C * B^j * (j.factorial : ℝ))
    (hbudget : B * ((J : ℝ) + 1) / h ≤ 1 / 2)
    (hbase : 1/2 ≤ ‖HigherOrder.finiteMarkedFactor f h J (PositiveConvolution.planarInverse P x)‖) :
    IntegrableOn (fun t : ℝ => compactCenteredFiniteModel P Bc S l f h J x (Complex.I*(t : ℂ)))
      (Icc (-T) T) := by
  have hmodel := compact_centered_finite_model_gevrey_one_growth P Bc S l f x r C B h J
    hr hC hB hh hphase hamp hbudget hbase
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have hz : Complex.I*(t : ℂ) ∈ Metric.ball (0 : ℂ) (r * Real.sqrt h) := by
    rw [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt hTR
  have hct : ContinuousAt
      (fun s : ℝ => compactCenteredFiniteModel P Bc S l f h J x (Complex.I*(s : ℂ))) t := by
    exact ContinuousAt.comp
      (g := compactCenteredFiniteModel P Bc S l f h J x)
      (f := fun s : ℝ => Complex.I*(s : ℂ))
      (hmodel.1 _ hz).continuousAt (by fun_prop)
  exact hct.continuousWithinAt
end WP.Analysis.V5
