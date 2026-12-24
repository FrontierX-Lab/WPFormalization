import Papers.WP.Proof.HigherOrder.V5OriginActualModelComparison
import Papers.WP.Proof.HigherOrder.V5OriginCanonicalModel
import Papers.WP.Proof.Analysis.GevreyOneOptimalTruncation

/-! Actual origin extraction, including zero frequency, follows from the same
real marked G1 optimal model. Fixed-circle comparison and actual finite-model
coefficients give the original extractedCoefficient with a single factorial
on a linear order range. The P-only marked producer remains separate. -/
noncomputable section
open Set Filter WP.HigherOrder
open scoped Topology
namespace WP.Analysis.V5
lemma origin_extracted_expansion_gevrey_one_of_marked_model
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
    ∃ ν0 Ce Be c H : ℝ, 0 < ν0 ∧ 0 < Ce ∧ 0 < Be ∧ 0 < c ∧ 0 < H ∧
      ∀ g k K : ℕ, H ≤ (complexity g p:ℝ) → (k:ℝ)/(complexity g p:ℝ) ≤ ν0 →
        (K:ℝ) ≤ c*(complexity g p:ℝ) →
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
        ∑ j ∈ Finset.range (K+1), HigherOrder.extractedCoefficient P p j
          (densityY (2*(k:ℝ)/(complexity g p:ℝ)))/(complexity g p:ℝ)^j| ≤
        Ce*Be^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨S,Bc,νa,Ca,ba,Ha,hνa,hCa,hba,hHa,hS,hBc,hSr,hBr,hactual⟩ :=
    origin_actual_coefficient_model_comparison_gevrey_one P p hp Ω f C B κ a H0
      hΩ hcover hC hB hκ ha hH0 hf hrest hbound hmodels
  obtain ⟨δm,Cm,Bm,hδm,hCm,hBm,hmodel⟩ :=
    HigherOrder.V5.fixed_source_origin_canonical_model_expansion_gevrey_one P p hp Ω f C B
      hΩ hcover hC hB hf hf0 hrest hbound S Bc hS hBc hSr hBr
  let ν0 : ℝ := min νa δm
  let Ce : ℝ := Ca+Cm
  let Be : ℝ := Bm+ba⁻¹
  let c : ℝ := min κ (1/2)
  let H : ℝ := Ha+H0+1
  have hν0 : 0 < ν0 := lt_min hνa hδm
  have hCe : 0 < Ce := add_pos hCa hCm
  have hBe : 0 < Be := add_pos hBm (inv_pos.mpr hba)
  have hc : 0 < c := lt_min hκ (by norm_num)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨ν0,Ce,Be,c,H,hν0,hCe,hBe,hc,hH,?_⟩
  intro g k K hg hν hK
  let h : ℝ := complexity g p
  let J : ℕ := ⌊κ*h⌋₊
  have hhA : Ha ≤ h := by dsimp [H] at hg; linarith
  have hh0 : H0 ≤ h := by dsimp [H] at hg; linarith
  have hh1 : 1 ≤ h := by dsimp [H] at hg; linarith
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hs : Stable g p := by
    have hn : 0 < complexity g p := by
      exact_mod_cast (show (0:ℝ) < (complexity g p:ℝ) from hh)
    unfold Stable complexity at *
    omega
  have hKκ : (K:ℝ) ≤ κ*h :=
    hK.trans (mul_le_mul_of_nonneg_right (min_le_left κ (1/2)) hh.le)
  have hKJ : K ≤ J := Nat.le_floor hKκ
  have hKhalf : (K:ℝ) ≤ h/2 := by
    have ht := hK.trans (mul_le_mul_of_nonneg_right (min_le_right κ (1/2)) hh.le)
    linarith
  have hAct := hactual g k hhA (hν.trans (min_le_left νa δm))
  have hMod := hmodel g k K J hh (hν.trans (min_le_right νa δm)) hKhalf hKJ
    (hmodels g hh0).1
  have hcoef : WP.coeff (iteratedDeriv p (Phi P g)) k =
      (realCoeff (iteratedDeriv p (Phi P g)) k:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using (marked_generating_nonnegative_coefficients P g p hp hs k).2
  have hsum : (∑j∈Finset.range (K+1),(h:ℂ)⁻¹^j *
      (HigherOrder.extractedCoefficient P p j (densityY (2*(k:ℝ)/h)):ℂ)) =
      ((∑j∈Finset.range (K+1),HigherOrder.extractedCoefficient P p j
        (densityY (2*(k:ℝ)/h))/h^j:ℝ):ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [inv_pow]
    ring
  have htri := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hAct hMod)
  rw [hcoef,hsum,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at htri
  have hExp := exp_neg_linear_gevrey_one_bound ba h hba hh (K+1)
  have hBmB : Bm ≤ Be := le_add_of_nonneg_right (inv_pos.mpr hba).le
  have hExpB : ba⁻¹ ≤ Be := by dsimp [Be]; linarith
  have hpow1 : Bm^(K+1) ≤ Be^(K+1) := pow_le_pow_left₀ hBm.le hBmB _
  have hpow2 : (ba⁻¹)^(K+1) ≤ Be^(K+1) :=
    pow_le_pow_left₀ (inv_pos.mpr hba).le hExpB _
  calc
    _ ≤ Ca*Real.exp (-ba*h)+Cm*Bm^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := htri
    _ ≤ Ca*((ba⁻¹)^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) +
        Cm*Bm^(K+1)*((K+1).factorial:ℝ)/h^(K+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hExp hCa.le) le_rfl
    _ ≤ Ca*(Be^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) +
        Cm*Be^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by gcongr
    _ = _ := by dsimp [Ce]; ring
end WP.Analysis.V5
