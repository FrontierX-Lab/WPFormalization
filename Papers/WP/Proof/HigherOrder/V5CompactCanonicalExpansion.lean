import Papers.WP.Proof.HigherOrder.V5CompactActualModelComparison
import Papers.WP.Proof.HigherOrder.V5CompactRawGaussian

/-! Actual compact coefficient extraction with the original raw/canonical
coefficients follows from the real marked G1 optimal-model theorem. The
analytic and Fourier comparison is proved here; the marked producer is an
explicit lower-level dependency, not an extraction conclusion or new field. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma compact_raw_expansion_gevrey_one_of_marked_model
    (P:PsiTheory)(p:ℕ)(hp:1≤p)
    (α β:ℝ)(hα:0<α)(hαβ:α≤β)(hβc:β<xCritical)
    (Ω:Set ℂ)(f:ℕ→ℂ→ℂ)(C B κ a H0:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(hκ:0<κ)(ha:0<a)(hH0:0<H0)
    (hf:∀j,AnalyticOnNhd ℂ (f j) Ω)
    (hrest:∀j Y,Y∈Icc (0:ℝ) y₀→f j (Y:ℂ)=(HigherOrder.markedCoefficient P p j Y:ℂ))
    (hbound:∀j z,z∈Ω→‖f j z‖≤C*B^j*(j.factorial:ℝ))
    (hmodels:∀g:ℕ,H0≤(complexity g p:ℝ)→
      let h:ℝ:=complexity g p
      let J:=⌊κ*h⌋₊
      B*((J:ℝ)+1)/h≤1/2 ∧
      (∀z∈Ω,‖HigherOrder.finiteMarkedFactor f h J z-1‖≤2*C*B/h ∧
        1/2≤‖HigherOrder.finiteMarkedFactor f h J z‖ ∧
        ‖HigherOrder.finiteMarkedFactor f h J z‖≤2 ∧ HigherOrder.finiteMarkedFactor f h J z≠0) ∧
      (∀Y∈Icc (0:ℝ) y₀,HigherOrder.finiteMarkedFactor f h J (Y:ℂ)=(HigherOrder.realFiniteMarkedFactor P p h J Y:ℂ)) ∧
      (∀Y∈Ico (0:ℝ) y₀,|(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
        HigherOrder.realFiniteMarkedFactor P p h J Y-1|≤2*C*Real.exp (-a*h))) :
    ∃Ce Be c H:ℝ,0<Ce ∧ 0<Be ∧ 0<c ∧ 0<H ∧
      ∀g k K:ℕ,H≤(complexity g p:ℝ)→(K:ℝ)≤c*(complexity g p:ℝ)→
      ∀x∈Icc α β,(k:ℝ)=(complexity g p:ℝ)*WP.Psi x→
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k-
        ∑j∈Finset.range (K+1),HigherOrder.rawExtractedCoefficient P p j (inverseY x)/(complexity g p:ℝ)^j|≤
      Ce*Be^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨S,l,Bc,hData,hBc,hcaps⟩ := compact_actual_coefficient_model_comparison_gevrey_one P p hp α β hα hαβ hβc
    Ω f C B κ a H0 hΩ hcover hC hB hκ ha hH0 hf hrest hbound hmodels
  obtain ⟨ρ,hρ,hraw⟩ :=
    compact_original_raw_uniform_gaussian_gevrey_one P p hp α β hα hαβ hβc
      S l Bc Ω f C B hΩ hcover hC hB hf hrest hbound (by
        intro x hx
        have hd := hData x hx
        exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.2.2.1,hd.2.2.2.2.2.2⟩) hBc
  obtain ⟨τ,Cm,bm,Hm,hτ,hτρ,hCm,hbm,hHm,hactual⟩ := hcaps ρ hρ
  obtain ⟨Ar,Er,cr,Hr,hAr,hEr,hcr,hHr,hrawerr⟩:=hraw τ ⟨hτ,hτρ⟩
  let Be:ℝ:=Er+bm⁻¹
  let Ce:ℝ:=Ar+Cm
  let c:ℝ:=min cr κ
  let H:ℝ:=Hm+Hr+H0+1
  have hBe:0<Be:=by dsimp[Be];positivity
  have hCe:0<Ce:=by dsimp[Ce];positivity
  have hc:0<c:=lt_min hcr hκ
  have hH:0<H:=by dsimp[H];positivity
  refine ⟨Ce,Be,c,H,hCe,hBe,hc,hH,?_⟩
  intro g k K hg hK x hx hroot
  let h:ℝ:=complexity g p
  let J:ℕ:=⌊κ*h⌋₊
  have hhM:Hm≤h:=by dsimp[H] at hg;linarith
  have hhR:Hr≤h:=by dsimp[H] at hg;linarith
  have hh0:H0≤h:=by dsimp[H] at hg;linarith
  have hh1:1≤h:=by dsimp[H] at hg;linarith
  have hh:0<h:=by linarith
  have hKκ:(K:ℝ)≤κ*h:=hK.trans
    (mul_le_mul_of_nonneg_right (min_le_right cr κ) hh.le)
  have hKJ:K≤J:=Nat.le_floor hKκ
  have hKcr:(K:ℝ)≤cr*h:=hK.trans
    (mul_le_mul_of_nonneg_right (min_le_left cr κ) hh.le)
  have heRaw:=hrawerr x hx h hhR J K hKJ (hmodels g hh0).1 hKcr
  rw[←hroot] at heRaw
  have heActual:=hactual g hhM x hx k hroot
  have hsum:(∑j∈Finset.range (K+1),(HigherOrder.rawExtractedCoefficient P p j (inverseY x):ℂ)/(h:ℂ)^j)=
      ((∑j∈Finset.range (K+1),HigherOrder.rawExtractedCoefficient P p j (inverseY x)/h^j:ℝ):ℂ) := by
    push_cast
    rfl
  have htri:= (norm_sub_le_norm_sub_add_norm_sub
      (((realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k:ℝ):ℂ))
      ((finiteMorseSourceIntegral (fun u:ℂ=>centeredExponentialPhase S l ((x:ℂ),u))
          (fun s u=>compactPremorseAmplitude P Bc l f s ((x:ℂ),u)) h τ J/
          (Real.sqrt (2*Real.pi):ℂ))*(((poissonNormalizer k)⁻¹:ℝ):ℂ))
      (∑j∈Finset.range (K+1),(HigherOrder.rawExtractedCoefficient P p j (inverseY x):ℂ)/(h:ℂ)^j)).trans
      (add_le_add heActual heRaw)
  rw[hsum,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at htri
  have hExp := exp_neg_linear_gevrey_one_bound bm h hbm hh (K+1)
  have hErBe : Er ≤ Be := le_add_of_nonneg_right (inv_pos.mpr hbm).le
  have hExpB : bm⁻¹ ≤ Be := by dsimp [Be]; linarith
  have hpow1 : Er^(K+1) ≤ Be^(K+1) := pow_le_pow_left₀ hEr.le hErBe _
  have hpow2 : (bm⁻¹)^(K+1) ≤ Be^(K+1) :=
    pow_le_pow_left₀ (inv_pos.mpr hbm).le hExpB _
  calc
    _ ≤ Cm*Real.exp (-bm*h)+Ar*Er^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := htri
    _ ≤ Cm*((bm⁻¹)^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) +
        Ar*Er^(K+1)*((K+1).factorial:ℝ)/h^(K+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hExp hCm.le) le_rfl
    _ ≤ Cm*(Be^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) +
        Ar*Be^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by gcongr
    _ = _ := by dsimp [Ce]; ring

lemma compact_extracted_expansion_gevrey_one_of_marked_model
    (P:PsiTheory)(p:ℕ)(hp:1≤p)
    (α β:ℝ)(hα:0<α)(hαβ:α≤β)(hβc:β<xCritical)
    (Ω:Set ℂ)(f:ℕ→ℂ→ℂ)(C B κ a H0:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(hκ:0<κ)(ha:0<a)(hH0:0<H0)
    (hf:∀j,AnalyticOnNhd ℂ (f j) Ω)
    (hrest:∀j Y,Y∈Icc (0:ℝ) y₀→f j (Y:ℂ)=(HigherOrder.markedCoefficient P p j Y:ℂ))
    (hbound:∀j z,z∈Ω→‖f j z‖≤C*B^j*(j.factorial:ℝ))
    (hmodels:∀g:ℕ,H0≤(complexity g p:ℝ)→
      let h:ℝ:=complexity g p
      let J:=⌊κ*h⌋₊
      B*((J:ℝ)+1)/h≤1/2 ∧
      (∀z∈Ω,‖HigherOrder.finiteMarkedFactor f h J z-1‖≤2*C*B/h ∧
        1/2≤‖HigherOrder.finiteMarkedFactor f h J z‖ ∧
        ‖HigherOrder.finiteMarkedFactor f h J z‖≤2 ∧ HigherOrder.finiteMarkedFactor f h J z≠0) ∧
      (∀Y∈Icc (0:ℝ) y₀,HigherOrder.finiteMarkedFactor f h J (Y:ℂ)=(HigherOrder.realFiniteMarkedFactor P p h J Y:ℂ)) ∧
      (∀Y∈Ico (0:ℝ) y₀,|(Real.pi*markedF P g p (XR Y)/markedModel g p Y)/
        HigherOrder.realFiniteMarkedFactor P p h J Y-1|≤2*C*Real.exp (-a*h))) :
    ∃Ce Be c H:ℝ,0<Ce ∧ 0<Be ∧ 0<c ∧ 0<H ∧
      ∀g k K:ℕ,H≤(complexity g p:ℝ)→(K:ℝ)≤c*(complexity g p:ℝ)→
      ∀x∈Icc α β,(k:ℝ)=(complexity g p:ℝ)*WP.Psi x→
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k-
        ∑j∈Finset.range (K+1),HigherOrder.extractedCoefficient P p j (inverseY x)/(complexity g p:ℝ)^j|≤
      Ce*Be^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨Ce,Be,c,H,hCe,hBe,hc,hH,herror⟩ :=
    compact_raw_expansion_gevrey_one_of_marked_model P p hp α β hα hαβ hβc
      Ω f C B κ a H0 hΩ hcover hC hB hκ ha hH0 hf hrest hbound hmodels
  refine ⟨Ce,Be,c,H,hCe,hBe,hc,hH,?_⟩
  intro g k K hg hK x hx hroot
  have hxI : x ∈ Ico (0 : ℝ) xCritical := ⟨(hα.trans_le hx.1).le,hx.2.trans_lt hβc⟩
  have hY := (inverseY_branch x hxI).1
  have hY0 : inverseY x ≠ 0 := by
    intro hz
    have he := (inverseY_branch x hxI).2
    rw [hz,XR_zero] at he
    linarith [hα.trans_le hx.1]
  have hYcrit : inverseY x ≠ y₀ := ne_of_lt hY.2
  simpa only [HigherOrder.extractedCoefficient,ite_eq_right hY0,ite_eq_right hYcrit]
    using herror g k K hg hK x hx hroot
end WP.Analysis.V5
