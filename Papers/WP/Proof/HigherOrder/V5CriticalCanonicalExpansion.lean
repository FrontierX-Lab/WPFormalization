import Papers.WP.Proof.HigherOrder.V5CriticalActualModelComparison
import Papers.WP.Proof.HigherOrder.V5CriticalRawGaussian

/-! Actual critical coefficient extraction with the unchanged canonical
coefficients has a single-factorial remainder on a linear order window.
The real marked G1 optimal-model producer remains the displayed lower-level
dependency; all critical complex and Fourier comparison is proved. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma critical_raw_expansion_gevrey_one_of_marked_model
    (d:CriticalGaussianCoordinateData)(P:PsiTheory)(p:ℕ)(hp:1≤p)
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
    ∃R Ce Be c H:ℝ,0<R ∧ R<y₀ ∧ 0<Ce ∧ 0<Be ∧ 0<c ∧ 0<H ∧
      ∀g k K:ℕ,H≤(complexity g p:ℝ)→(K:ℝ)≤c*(complexity g p:ℝ)→
      ∀δ∈Ioo (0:ℝ) R,(k:ℝ)=(complexity g p:ℝ)*WP.Psi (XR (y₀-δ))→
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k-
        ∑j∈Finset.range (K+1),HigherOrder.rawExtractedCoefficient P p j (y₀-δ)/(complexity g p:ℝ)^j|≤
      Ce*Be^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨Q,hQ,hQ0,hQphys,hcaps⟩:=critical_actual_coefficient_model_comparison_gevrey_one d P p hp Ω f C B κ a H0
    hΩ hcover hC hB hκ ha hH0 hf hrest hbound hmodels
  obtain ⟨Rr,ρ,hRr,hRry,hρ,hraw⟩:=
    critical_original_raw_uniform_gaussian_gevrey_one d P p hp Q Ω f C B
      hQ hQ0 hQphys hΩ hcover hC hB hf hrest hbound
  obtain ⟨R,τ,Cm,bm,Hm,hR,hRRr,hRy,hτ,hτρ,hCm,hbm,hHm,hactual⟩:=hcaps Rr ρ hRr hρ
  obtain ⟨Ar,Er,cr,Hr,hAr,hEr,hcr,hHr,hrawerr⟩:=hraw τ ⟨hτ,hτρ⟩
  let Be:ℝ:=Er+bm⁻¹
  let Ce:ℝ:=Ar+Cm
  let c:ℝ:=min cr κ
  let H:ℝ:=Hm+Hr+H0+1
  have hBe:0<Be:=by dsimp[Be];positivity
  have hCe:0<Ce:=by dsimp[Ce];positivity
  have hc:0<c:=lt_min hcr hκ
  have hH:0<H:=by dsimp[H];positivity
  refine ⟨R,Ce,Be,c,H,hR,hRy,hCe,hBe,hc,hH,?_⟩
  intro g k K hg hK δ hδ hroot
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
  have hδr:δ∈Ioo (0:ℝ) Rr:=⟨hδ.1,hδ.2.trans_le hRRr⟩
  have heRaw:=hrawerr δ hδr h hhR J K hKJ (hmodels g hh0).1 hKcr
  rw[←hroot] at heRaw
  have heActual:=hactual g hhM δ hδ k hroot
  have hsum:(∑j∈Finset.range (K+1),(HigherOrder.rawExtractedCoefficient P p j (y₀-δ):ℂ)/(h:ℂ)^j)=
      ((∑j∈Finset.range (K+1),HigherOrder.rawExtractedCoefficient P p j (y₀-δ)/h^j:ℝ):ℂ) := by
    push_cast
    rfl
  have htri:= (norm_sub_le_norm_sub_add_norm_sub
      (((realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k:ℝ):ℂ))
      ((finiteMorseSourceIntegral (fun u:ℂ=>d.kernel.centeredPhase d.L d.q ((δ:ℂ),u))
          (fun s u=>d.preMorseAmplitude Q p f s ((δ:ℂ),u)) h τ J/
          (Real.sqrt (2*Real.pi):ℂ))*(((poissonNormalizer k)⁻¹:ℝ):ℂ))
      (∑j∈Finset.range (K+1),(HigherOrder.rawExtractedCoefficient P p j (y₀-δ):ℂ)/(h:ℂ)^j)).trans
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

lemma critical_extracted_expansion_gevrey_one_of_marked_model
    (d:CriticalGaussianCoordinateData)(P:PsiTheory)(p:ℕ)(hp:1≤p)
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
    ∃R Ce Be c H:ℝ,0<R ∧ R<y₀ ∧ 0<Ce ∧ 0<Be ∧ 0<c ∧ 0<H ∧
      ∀g k K:ℕ,H≤(complexity g p:ℝ)→(K:ℝ)≤c*(complexity g p:ℝ)→
      ∀δ∈Ioo (0:ℝ) R,(k:ℝ)=(complexity g p:ℝ)*WP.Psi (XR (y₀-δ))→
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k-
        ∑j∈Finset.range (K+1),HigherOrder.extractedCoefficient P p j (y₀-δ)/(complexity g p:ℝ)^j|≤
      Ce*Be^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨R,Ce,Be,c,H,hR,hRy,hCe,hBe,hc,hH,herror⟩ :=
    critical_raw_expansion_gevrey_one_of_marked_model d P p hp Ω f C B κ a H0
      hΩ hcover hC hB hκ ha hH0 hf hrest hbound hmodels
  refine ⟨R,Ce,Be,c,H,hR,hRy,hCe,hBe,hc,hH,?_⟩
  intro g k K hg hK δ hδ hroot
  have hY0 : y₀-δ ≠ 0 := by linarith [hδ.2.trans hRy]
  have hYc : y₀-δ ≠ y₀ := by linarith [hδ.1]
  simpa only [HigherOrder.extractedCoefficient,ite_eq_right hY0,ite_eq_right hYc]
    using herror g k K hg hK δ hδ hroot
end WP.Analysis.V5
