import Papers.WP.Proof.HigherOrder.V5MatchedOriginPoissonData
import Papers.WP.Proof.HigherOrder.FixedSourceOriginCanonicalModel

/-! The same finite origin model has the original canonical extraction
coefficients, including the prescribed zero-density endpoint, with one
factorial under the linear source budget. The final lemma preserves any
already chosen source with the original physical phase/amplitude germs. -/
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology
lemma origin_canonical_model_expansion_gevrey_one (P:PsiTheory)(p:ℕ)(hp:1≤p)
    (Ω:Set ℂ)(L:ℕ→ℂ→ℂ)(C B:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)(hL0:∀z,L 0 z=1)
    (hLr:∀j Y,Y∈Icc (0:ℝ) y₀→L j (Y:ℂ)=(markedCoefficient P p j Y:ℂ))
    (hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ)):
    ∃(S Bc:ℂ→ℂ)(δ E D:ℝ),0<δ ∧ 0<E ∧ 0<D ∧
      AnalyticAt ℂ S 0 ∧ AnalyticAt ℂ Bc 0 ∧ S 0=0 ∧ Bc 0=1 ∧
      (∀ᶠt:ℝ in 𝓝 0,0≤t→S (t:ℂ)=(extractionS t:ℂ)) ∧
      (∀ᶠt:ℝ in 𝓝 0,0≤t→Bc (t:ℂ)=(extractionB p t:ℂ)) ∧
      ∀g k K J:ℕ,0<(complexity g p:ℝ)→(k:ℝ)/(complexity g p:ℝ)≤δ→
        (K:ℝ)≤(complexity g p:ℝ)/2→K≤J→B*((J:ℝ)+1)/(complexity g p:ℝ)≤1/2→
        ‖WP.coeff (normalizedFiniteMarkedModel P g p S Bc L J) k /
          ((Real.pi*extractionQ g p k/markedModel g p 0:ℝ):ℂ)-
          ∑n∈Finset.range (K+1),((complexity g p:ℝ):ℂ)⁻¹^n*
            (extractedCoefficient P p n (densityY (2*(k:ℝ)/(complexity g p:ℝ))):ℂ)‖≤
          E*D^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1):=by
  obtain ⟨S,Bc,Z,δ,E,D,hδ,hE,hD,hS,hS0,hSd,hBc0,hBc,hSr,hBr,hcoef,hzero,hraw,herror⟩:=
    matched_origin_poisson_data_gevrey_one P p hp Ω L C B hΩ hcover hC hB hLa hL0 hLr hLb
  refine ⟨S,Bc,δ/2,E,D,half_pos hδ,hE,hD,hS,hBc,hS0,hBc0,hSr,hBr,?_⟩
  intro g k K J hh hν hK hKJ hbudget
  let ν:ℝ:=(k:ℝ)/(complexity g p:ℝ)
  have hν0:0≤ν:=by dsimp[ν];positivity
  have hνδ:ν<δ:=hν.trans_lt (half_lt_self hδ)
  have hdy:∀n,normalizedPoissonFamilyCoefficient (fun s=>originPoissonAmplitude P p s Bc L Z) n (ν:ℂ)=
      (extractedCoefficient P p n (densityY (2*ν)):ℂ):=by
    intro n
    by_cases hv:ν=0
    · have hy0:densityY 0=0:=by
        have hs:=WP.Analysis.densityY_spec 0 le_rfl
        exact WP.Analysis.density_strictMonoOn.injOn hs.1 ⟨le_rfl,y₀_pos⟩ (hs.2.trans density_zero_value.symm)
      simp only[hv,mul_zero,Complex.ofReal_zero,hy0,extractedCoefficient_at_zero]
      exact hzero n
    · have hνp:0<ν:=lt_of_le_of_ne hν0 (Ne.symm hv)
      have hs:=WP.Analysis.densityY_spec (2*ν) (by positivity)
      have hY0:densityY (2*ν)≠0:=by
        intro h
        rw[h,density_zero_value] at hs
        linarith[hs.2]
      rw[hraw ν ⟨hνp,hνδ⟩ n,extractedCoefficient,ite_eq_right hY0,ite_eq_right (ne_of_lt hs.1.2)]
  dsimp only[ν] at hdy
  have he:=herror g k K J hh hνδ.le hK hKJ hbudget
  simp_rw[hdy] at he
  simpa only[mul_div_assoc] using he
lemma fixed_source_origin_canonical_model_expansion_gevrey_one (P:PsiTheory)(p:ℕ)(hp:1≤p)
    (Ω:Set ℂ)(L:ℕ→ℂ→ℂ)(C B:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(hLa:∀j,AnalyticOnNhd ℂ (L j) Ω)(hL0:∀z,L 0 z=1)
    (hLr:∀j Y,Y∈Icc (0:ℝ) y₀→L j (Y:ℂ)=(markedCoefficient P p j Y:ℂ))
    (hLb:∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ))
    (S0 Bc0:ℂ→ℂ)(hS0:AnalyticAt ℂ S0 0)(hBc0:AnalyticAt ℂ Bc0 0)
    (hSr0:∀ᶠt:ℝ in 𝓝 0,0≤t→S0 (t:ℂ)=(extractionS t:ℂ))
    (hBr0:∀ᶠt:ℝ in 𝓝 0,0≤t→Bc0 (t:ℂ)=(extractionB p t:ℂ)):
    ∃δ E D:ℝ,0<δ ∧ 0<E ∧ 0<D ∧
      ∀g k K J:ℕ,0<(complexity g p:ℝ)→(k:ℝ)/(complexity g p:ℝ)≤δ→
        (K:ℝ)≤(complexity g p:ℝ)/2→K≤J→B*((J:ℝ)+1)/(complexity g p:ℝ)≤1/2→
        ‖WP.coeff (normalizedFiniteMarkedModel P g p S0 Bc0 L J) k /
          ((Real.pi*extractionQ g p k/markedModel g p 0:ℝ):ℂ)-
          ∑n∈Finset.range (K+1),((complexity g p:ℝ):ℂ)⁻¹^n*
            (extractedCoefficient P p n (densityY (2*(k:ℝ)/(complexity g p:ℝ))):ℂ)‖≤
          E*D^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1):=by
  obtain ⟨S,Bc,δ,E,D,hδ,hE,hD,hS,hBc,hSz,hBcz,hSr,hBr,herror⟩:=
    origin_canonical_model_expansion_gevrey_one P p hp Ω L C B hΩ hcover hC hB hLa hL0 hLr hLb
  obtain ⟨δg,hδg,he⟩:=normalizedFiniteMarkedModel_common_germ_of_real_trace P p S S0 Bc Bc0 L
    hS hS0 hBc hBc0 hSr hSr0 hBr hBr0
  have hc:=normalizedFiniteMarkedModel_coeff_eq_of_common_germ P p S S0 Bc Bc0 L δg hδg
    (fun z hz=>(he z hz).2.2)
  refine ⟨δ,E,D,hδ,hE,hD,?_⟩
  intro g k K J hh hν hK hKJ hbudget
  rw[←hc g J k]
  exact herror g k K J hh hν hK hKJ hbudget
end WP.HigherOrder.V5
