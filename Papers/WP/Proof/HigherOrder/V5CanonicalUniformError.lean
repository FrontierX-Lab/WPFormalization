import Papers.WP.Proof.HigherOrder.V5OriginCanonicalExpansion
import Papers.WP.Proof.HigherOrder.V5CriticalCanonicalExpansion
import Papers.WP.Proof.HigherOrder.V5CompactCanonicalExpansion

/-! All three actual extraction sectors have one common G1 bound before every
genus, frequency and order. This is a caller of the displayed real marked G1
optimal-model data, whose P-only producer is a separate v5 obligation. -/
noncomputable section
open Set Filter WP.HigherOrder
open scoped Topology
namespace WP.Analysis.V5
lemma gevrey_one_majorant_mono (A B C D h : ℝ) (N : ℕ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hAC : A ≤ C) (hBD : B ≤ D) (hh : 0 < h) :
    A*B^N*(N.factorial:ℝ)/h^N ≤ C*D^N*(N.factorial:ℝ)/h^N := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg hh.le _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hAC (pow_le_pow_left₀ hB hBD N) (pow_nonneg hB N) hC)
    (Nat.cast_nonneg _)

lemma critical_density_sector_gevrey_one_of_marked_model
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
    ∃R C B c H:ℝ,0<R ∧ R<y₀ ∧ 0<C ∧ 0<B ∧ 0<c ∧ 0<H ∧
      ∀g k K:ℕ,H≤(complexity g p:ℝ)→(K:ℝ)≤c*(complexity g p:ℝ)→
      let Y:=densityY (2*(k:ℝ)/(complexity g p:ℝ))
      y₀-R<Y→
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k-
        ∑j∈Finset.range (K+1),HigherOrder.extractedCoefficient P p j Y/(complexity g p:ℝ)^j|≤
      C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨R,C,B,c,H,hR,hRy,hC,hB,hc,hH,herror⟩:=critical_extracted_expansion_gevrey_one_of_marked_model d P p hp Ω f C B κ a H0
    hΩ hcover hC hB hκ ha hH0 hf hrest hbound hmodels
  refine ⟨R,C,B,c,H,hR,hRy,hC,hB,hc,hH,?_⟩
  intro g k K hg hK
  dsimp only
  intro hlarge
  let h:ℝ:=complexity g p
  let Y:ℝ:=densityY (2*(k:ℝ)/h)
  have hh:0<h:=hH.trans_le hg
  have hd:=densityY_spec (2*(k:ℝ)/h) (by positivity)
  have hlarge':y₀-R<Y:=hlarge
  have hδ:y₀-Y∈Ioo (0:ℝ) R:=⟨sub_pos.mpr hd.1.2,by linarith⟩
  have hΨ:WP.Psi (XR Y)=(2*(k:ℝ)/h)/2 := by
    dsimp only[WP.Psi]
    rw[inverseY_eq_of_root _ _ hd.1.2.le rfl,hd.2]
  have hroot:(k:ℝ)=h*WP.Psi (XR Y):=by rw[hΨ];field_simp[hh.ne']
  have he:=herror g k K hg hK (y₀-Y) hδ (by simpa only[sub_sub_cancel] using hroot)
  simpa only[sub_sub_cancel] using he

lemma canonical_uniform_coefficient_gevrey_one_error_of_marked_model
    (P:PsiTheory)(p:ℕ)(hp:1≤p)
    (Ω:Set ℂ)(f:ℕ→ℂ→ℂ)(C B κ a H0:ℝ)
    (hΩ:IsOpen Ω)(hcover:∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hC:0<C)(hB:0<B)(hκ:0<κ)(ha:0<a)(hH0:0<H0)
    (hf:∀j,AnalyticOnNhd ℂ (f j) Ω)
    (hf0 : ∀ z, f 0 z = 1)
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
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ∀ g k K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c * (complexity g p : ℝ) →
      let Y := densityY (2*(k : ℝ)/(complexity g p : ℝ))
      |realCoeff (iteratedDeriv p (Phi P g)) k / extractionQ g p k -
        ∑ j ∈ Finset.range (K+1), HigherOrder.extractedCoefficient P p j Y / (complexity g p : ℝ)^j| ≤
          C * B^(K+1) * ((K+1).factorial : ℝ) / (complexity g p : ℝ)^(K+1) := by
  obtain ⟨d⟩ := exists_criticalGaussianCoordinateData
  obtain ⟨ν0,Co,Bo,co,Ho,hν0,hCo,hBo,hco,hHo,ho⟩ := origin_extracted_expansion_gevrey_one_of_marked_model P p hp Ω f C B κ a H0
    hΩ hcover hC hB hκ ha hH0 hf hf0 hrest hbound hmodels
  obtain ⟨R,Cc,Bc,cc,Hc,hR,hRy,hCc,hBc,hcc,hHc,hcError⟩ := critical_density_sector_gevrey_one_of_marked_model d P p hp Ω f C B κ a H0
    hΩ hcover hC hB hκ ha hH0 hf hrest hbound hmodels
  let Ya := densityY ν0
  have hYa := densityY_spec ν0 hν0.le
  have hYap : 0 < Ya := by
    by_contra hn
    have he : Ya = 0 := le_antisymm (le_of_not_gt hn) hYa.1.1
    have hd : WP.density Ya = ν0 := hYa.2
    rw [he,density_zero_value] at hd
    linarith
  let xa := XR Ya
  let xb := XR (y₀-R)
  have hxap : 0 < xa := by
    simpa only [XR_zero] using XR_strictMonoOn (show (0 : ℝ) ∈ Iic y₀ from y₀_pos.le)
      (show Ya ∈ Iic y₀ from hYa.1.2.le) hYap
  have hyb : y₀-R ∈ Ioo (0 : ℝ) y₀ := ⟨by linarith,by linarith⟩
  have hxbp : 0 < xb := by
    simpa only [XR_zero] using XR_strictMonoOn (show (0 : ℝ) ∈ Iic y₀ from y₀_pos.le)
      (show y₀-R ∈ Iic y₀ from hyb.2.le) hyb.1
  have hxbc : xb < xCritical := XR_strictMonoOn
    (show y₀-R ∈ Iic y₀ from hyb.2.le) (show y₀ ∈ Iic y₀ from by simp) hyb.2
  let α : ℝ := min xa xb / 2
  let β : ℝ := (xb+xCritical)/2
  have hα : 0 < α := half_pos (lt_min hxap hxbp)
  have hαa : α ≤ xa := (half_le_self (lt_min hxap hxbp).le).trans (min_le_left _ _)
  have hαb : α ≤ xb := (half_le_self (lt_min hxap hxbp).le).trans (min_le_right _ _)
  have hxbβ : xb < β := by dsimp [β]; linarith
  have hβc : β < xCritical := by dsimp [β]; linarith
  have hαβ : α ≤ β := hαb.trans hxbβ.le
  obtain ⟨Cm,Bm,cm,Hm,hCm,hBm,hcm,hHm,hm⟩ := compact_extracted_expansion_gevrey_one_of_marked_model P p hp α β hα hαβ hβc
    Ω f C B κ a H0 hΩ hcover hC hB hκ ha hH0 hf hrest hbound hmodels
  let C : ℝ := Co+Cm+Cc
  let B : ℝ := Bo+Bm+Bc
  let c : ℝ := min co (min cm cc)
  let H : ℝ := Ho+Hm+Hc
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := lt_min hco (lt_min hcm hcc)
  have hH : 0 < H := by dsimp [H]; positivity
  have hCoC : Co ≤ C := by dsimp [C]; linarith
  have hCmC : Cm ≤ C := by dsimp [C]; linarith
  have hCcC : Cc ≤ C := by dsimp [C]; linarith
  have hBoB : Bo ≤ B := by dsimp [B]; linarith
  have hBmB : Bm ≤ B := by dsimp [B]; linarith
  have hBcB : Bc ≤ B := by dsimp [B]; linarith
  refine ⟨C,B,c,H,hC,hB,hc,hH,?_⟩
  intro g k K hg hK
  let h : ℝ := complexity g p
  let Y : ℝ := densityY (2*(k : ℝ)/h)
  have hhO : Ho ≤ h := by dsimp [H] at hg; linarith
  have hhM : Hm ≤ h := by dsimp [H] at hg; linarith
  have hhC : Hc ≤ h := by dsimp [H] at hg; linarith
  have hh : 0 < h := hH.trans_le hg
  have hKO : (K : ℝ) ≤ co * h := hK.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hKM : (K : ℝ) ≤ cm * h := hK.trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hh.le)
  have hKC : (K : ℝ) ≤ cc * h := hK.trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hh.le)
  by_cases hsmall : (k : ℝ)/h ≤ ν0
  · exact (ho g k K hhO hsmall hKO).trans
      (gevrey_one_majorant_mono Co Bo C B h (K+1) hBo.le hC.le hCoC hBoB hh)
  by_cases hlarge : y₀-R < Y
  · exact (hcError g k K hhC hKC hlarge).trans
      (gevrey_one_majorant_mono Cc Bc C B h (K+1) hBc.le hC.le hCcC hBcB hh)
  have hd := densityY_spec (2*(k : ℝ)/h) (by positivity)
  have hν : ν0 < (k : ℝ)/h := lt_of_not_ge hsmall
  have hYaY : Ya ≤ Y := by
    by_contra hn
    have he := density_strictMonoOn hd.1 hYa.1 (lt_of_not_ge hn)
    rw [hd.2,hYa.2] at he
    have he' : 2*(k : ℝ)/h = 2*((k : ℝ)/h) := by ring
    rw [he'] at he
    linarith
  have hYupper : Y ≤ y₀-R := le_of_not_gt hlarge
  let x : ℝ := XR Y
  have hxa : xa ≤ x := XR_strictMonoOn.monotoneOn
    (show Ya ∈ Iic y₀ from hYa.1.2.le) (show Y ∈ Iic y₀ from hd.1.2.le) hYaY
  have hxb : x ≤ xb := XR_strictMonoOn.monotoneOn
    (show Y ∈ Iic y₀ from hd.1.2.le) (show y₀-R ∈ Iic y₀ from hyb.2.le) hYupper
  have hx : x ∈ Icc α β := ⟨hαa.trans hxa,hxb.trans hxbβ.le⟩
  have hInv : inverseY x = Y := inverseY_eq_of_root x Y hd.1.2.le rfl
  have hPsi : WP.Psi x = (2*(k : ℝ)/h)/2 := by
    dsimp only [WP.Psi]
    rw [hInv,hd.2]
  have hroot : (k : ℝ) = h * WP.Psi x := by rw [hPsi]; field_simp [hh.ne']
  have he := hm g k K hhM hKM x hx hroot
  rw [hInv] at he
  exact he.trans (gevrey_one_majorant_mono Cm Bm C B h (K+1) hBm.le hC.le hCmC hBmB hh)
end WP.Analysis.V5
