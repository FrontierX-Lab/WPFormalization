import Papers.WP.Proof.HigherOrder.FirstExtractedCorrection
import Papers.WP.Proof.HigherOrder.CanonicalExpansionProof

/-! All three unchanged CG12 obligations: the actual degree-two formula,
its analytic zero-parameter extension, and the uniform K=1 remainder.
The original canonical coefficients and numerical WP model are retained. -/
noncomputable section
namespace WP.V5.Stage1.FirstCoefficients
open WP WP.HigherOrder Set Filter
open scoped Topology

/-- The full canonical first-coefficient bundle, with no replacement family. -/
theorem first_extracted_complete_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    (∀ Y ∈ Ioo (0:ℝ) y₀,
      extractedCoefficient P p 1 Y = markedCoefficient P p 1 Y -
      (((euler^[2]) (fun t => Real.log (extractionB p t))) (XR Y) +
        ((euler (fun t => Real.log (extractionB p t))) (XR Y))^2)/(2*euler Psi (XR Y)) +
      (euler (fun t => Real.log (extractionB p t))) (XR Y)*((euler^[2]) Psi) (XR Y)/
        (2*(euler Psi (XR Y))^2) +
      ((euler^[3]) Psi) (XR Y)/(8*(euler Psi (XR Y))^2) -
      5*(((euler^[2]) Psi) (XR Y))^2/(24*(euler Psi (XR Y))^3)+1/(12*Psi (XR Y))) ∧
    (∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = (extractedCoefficient P p 1 0:ℂ) ∧
      ∀ᶠ Y : ℝ in 𝓝[>] (0:ℝ), A (Y:ℂ) = (rawExtractedCoefficient P p 1 Y:ℂ)) ∧
    (∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ g k : ℕ, H ≤ (complexity g p:ℝ) →
      |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k-
        (1+extractedCoefficient P p 1 (densityY (2*(k:ℝ)/(complexity g p:ℝ)))/
          (complexity g p:ℝ))| ≤ C/(complexity g p:ℝ)^2) := by
  obtain ⟨C,B,c,H,hC,hB,hc,hH,hfamily,_hcont,_hcrit,herror,_hopt⟩ :=
    canonical_expansion_proof P p hp
  refine ⟨fun Y hY => first_extracted_correction P p Y hY,?_,?_⟩
  · obtain ⟨Ω,F,_hΩ,hcover,hFa,hFr,_hFb⟩ := hfamily
    have hzero : (0:ℂ) ∈ Ω := by
      simpa only [Complex.ofReal_zero] using hcover 0 ⟨le_rfl,y₀_pos.le⟩
    refine ⟨F 1,hFa 1 0 hzero,?_,?_⟩
    · simpa only [Complex.ofReal_zero] using hFr 1 0 ⟨le_rfl,y₀_pos.le⟩
    · filter_upwards [(eventually_lt_nhds y₀_pos).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with Y hY hYpos
      have hY' : Y ∈ Ioo (0:ℝ) y₀ := ⟨hYpos,hY⟩
      rw [hFr 1 Y ⟨hY'.1.le,hY'.2.le⟩,extractedCoefficient,
        ite_eq_right hY'.1.ne',ite_eq_right hY'.2.ne]
  · let D : ℝ := C*B^2*4
    refine ⟨D,max H ((1/c)^2),by dsimp [D]; positivity,
      hH.trans_le (le_max_left _ _),?_⟩
    intro g k hg
    let h : ℝ := complexity g p
    have hh : 0 < h := hH.trans_le ((le_max_left _ _).trans hg)
    have hlarge : (1/c)^2 ≤ h := (le_max_right _ _).trans hg
    have hwindow : (1 : ℝ) ≤ c*Real.sqrt h := by
      have ht := mul_le_mul_of_nonneg_left hlarge (sq_nonneg c)
      have he : c^2*(1/c)^2 = 1 := by field_simp
      rw [he] at ht
      have hsqrt := Real.sq_sqrt hh.le
      have hnonneg := mul_nonneg hc.le (Real.sqrt_nonneg h)
      nlinarith
    have he := herror g k 1 ((le_max_left _ _).trans hg)
      (by simpa only [Nat.cast_one] using hwindow)
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      extractedCoefficient_zero,pow_zero,div_one,pow_one,Nat.reduceAdd,
      Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one,
      Nat.cast_ofNat,mul_one,show (2:ℝ)^2 = 4 by norm_num,D] using he

end WP.V5.Stage1.FirstCoefficients
