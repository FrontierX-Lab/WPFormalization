import Papers.WP.Proof.HigherOrder.V5CanonicalUniformError
import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientExtension
import Papers.WP.Proof.Analysis.GevreyOneOptimalTruncation

/-! Full canonical G1 extraction from the explicitly displayed lower-level
marked G1 family and its real optimal-model estimate. All constants precede
genus, frequency and order; the original actual coefficients and endpoint
values are retained. The P-only producer of the marked input is not asserted. -/
noncomputable section
open Set Filter WP.HigherOrder
open scoped Topology
namespace WP.Analysis.V5
theorem canonical_expansion_gevrey_one_of_marked_model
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
      (∃ (Ωa : Set ℂ) (F : ℕ → ℂ → ℂ),
        IsOpen Ωa ∧ (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωa) ∧
        (∀ j, AnalyticOnNhd ℂ (F j) Ωa) ∧
        (∀ j Y, Y ∈ Icc (0:ℝ) y₀ → F j (Y:ℂ) = (extractedCoefficient P p j Y:ℂ)) ∧
        ∀ j z, z ∈ Ωa → ‖F j z‖ ≤ C*B^j*(j.factorial:ℝ)) ∧
      (∀ j, ContinuousOn (extractedCoefficient P p j) (Icc (0:ℝ) y₀)) ∧
      (∀ Y, extractedCoefficient P p 0 Y = 1) ∧
      (∀ j, extractedCoefficient P p j 0 = markedCoefficient P p j 0) ∧
      (∀ j, extractedCoefficient P p j y₀ = criticalExtractedCoefficient P p j) ∧
      (∀ g k K : ℕ, H ≤ (complexity g p:ℝ) → (K:ℝ) ≤ c*(complexity g p:ℝ) →
        let Y := densityY (2*(k:ℝ)/(complexity g p:ℝ))
        |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
          ∑ j ∈ Finset.range (K+1), extractedCoefficient P p j Y/(complexity g p:ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1)) ∧
      (∃ c' a' H' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a' ∧ 0 < H' ∧
        ∀ g k : ℕ, H' ≤ (complexity g p:ℝ) →
        let Y := densityY (2*(k:ℝ)/(complexity g p:ℝ))
        |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
          ∑ j ∈ Finset.range (⌊c'*(complexity g p:ℝ)⌋₊+1),
            extractedCoefficient P p j Y/(complexity g p:ℝ)^j| ≤
              C*Real.exp (-a'*(complexity g p:ℝ))) := by
  obtain ⟨Ce,Be,c,H,hCe,hBe,hc,hH,herror⟩ :=
    canonical_uniform_coefficient_gevrey_one_error_of_marked_model P p hp Ω f C B κ a H0
      hΩ hcover hC hB hκ ha hH0 hf hf0 hrest hbound hmodels
  obtain ⟨Ca,Ba,hCa,hBa,Ωa,F,hΩa,hcovera,hFa,hFr,hFb⟩ :=
    canonical_coefficient_gevrey_one_extension_of_marked_family P p hp Ω f C B
      hΩ hcover hC hB hf hf0 hrest hbound
  let C : ℝ := Ce+Ca
  let B : ℝ := Be+Ba
  have hC : 0 < C := add_pos hCe hCa
  have hB : 0 < B := add_pos hBe hBa
  have hCeC : Ce ≤ C := by dsimp [C]; linarith
  have hCaC : Ca ≤ C := by dsimp [C]; linarith
  have hBeB : Be ≤ B := by dsimp [B]; linarith
  have hBaB : Ba ≤ B := by dsimp [B]; linarith
  have hfamily : ∀ j z, z ∈ Ωa → ‖F j z‖ ≤ C*B^j*(j.factorial:ℝ) := by
    intro j z hz
    exact (hFb j z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hCaC (pow_le_pow_left₀ hBa.le hBaB j) (pow_nonneg hBa.le _) hC.le)
      (Nat.cast_nonneg _))
  have hcont : ∀ j, ContinuousOn (extractedCoefficient P p j) (Icc (0:ℝ) y₀) := by
    intro j
    have ht : ContinuousOn (fun Y : ℝ => (F j (Y:ℂ)).re) (Icc (0:ℝ) y₀) := by
      intro Y hY
      have hF : ContinuousAt (fun t : ℝ => F j (t:ℂ)) Y :=
        ContinuousAt.comp (f := fun t : ℝ => (t:ℂ)) (x := Y)
          (hFa j (Y:ℂ) (hcovera Y hY)).continuousAt Complex.continuous_ofReal.continuousAt
      exact (Complex.continuous_re.continuousAt.comp hF).continuousWithinAt
    apply ht.congr
    intro Y hY
    exact (congrArg Complex.re (hFr j Y hY)).trans (Complex.ofReal_re _) |>.symm
  have herr : ∀ g k K : ℕ, H ≤ (complexity g p:ℝ) →
      (K:ℝ) ≤ c*(complexity g p:ℝ) →
      let Y := densityY (2*(k:ℝ)/(complexity g p:ℝ))
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
        ∑ j ∈ Finset.range (K+1), extractedCoefficient P p j Y/(complexity g p:ℝ)^j| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
    intro g k K hg hK
    exact (herror g k K hg hK).trans (gevrey_one_majorant_mono Ce Be C B
      (complexity g p:ℝ) (K+1) hBe.le hC.le hCeC hBeB (hH.trans_le hg))
  refine ⟨C,B,c,H,hC,hB,hc,hH,⟨Ωa,F,hΩa,hcovera,hFa,hFr,hfamily⟩,hcont,
    (fun Y => extractedCoefficient_zero P p Y),
    (fun j => extractedCoefficient_at_zero P p j),?_,herr,?_⟩
  · intro j
    simp [extractedCoefficient,y₀_pos.ne']
  · obtain ⟨c',a',Hopt,hc',hc'c,ha',hHopt,hopt⟩ := gevreyOne_optimal_scalar B c hB hc
    refine ⟨c',a',max H Hopt,hc',hc'c,ha',hH.trans_le (le_max_left _ _),?_⟩
    intro g k hg
    let h : ℝ := complexity g p
    let K : ℕ := ⌊c'*h⌋₊
    have hgH : H ≤ h := (le_max_left _ _).trans hg
    have hgOpt : Hopt ≤ h := (le_max_right _ _).trans hg
    have hh : 0 < h := hH.trans_le hgH
    have hK : (K:ℝ) ≤ c*h :=
      (Nat.floor_le (mul_nonneg hc'.le hh.le)).trans
        (mul_le_mul_of_nonneg_right hc'c hh.le)
    have he := herr g k K hgH hK
    have ht := hopt h hgOpt
    change B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) ≤ Real.exp (-a'*h) at ht
    exact he.trans (by convert mul_le_mul_of_nonneg_left ht hC.le using 1; ring)

end WP.Analysis.V5
