import Papers.WP.Proof.Spectral.Huang.Mean.ActualTraceMoment

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CriticalMeanProof
open Set Real Polynomial DetectorProof

lemma cancellation_triangle (a p lead k E value corr : ℝ) :
    |a+p+E-(1-corr)*value-k|≤
      |a|+|p|+|lead-value|+|E-lead-k|+|corr*value| := by
  have he : a+p+E-(1-corr)*value-k=a+p+(lead-value)+(E-lead-k)+corr*value := by ring
  rw [he]
  linarith [abs_add_le a p,abs_add_le (a+p) (lead-value),
    abs_add_le (a+p+(lead-value)) (E-lead-k),
    abs_add_le (a+p+(lead-value)+(E-lead-k)) (corr*value)]

lemma exceptionalTest_zero_below_one (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (x : ℝ) (hx : x≤1) : ξ x=0 := by
  by_contra h
  have ht : x∈tsupport ξ := subset_tsupport ξ h
  have hh : 1<x := hξ.2.2 ht
  linarith

lemma realPolynomialNorm_le_approx_flat (b : HuangBump) (ha : 1≤huangMultiplierA b)
    (ξ : ℝ → ℝ) (hξ : ∀ x ∈ Icc 0 (1:ℝ), ξ x=0) (p : Polynomial ℝ) (δ : ℝ)
    (hδ : ∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) :
    realPolynomialNorm p≤δ := by
  apply csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)).image _)
  rintro y ⟨x,hx,rfl⟩
  have hx' : x∈Icc 0 (huangMultiplierA b) := ⟨hx.1,hx.2.trans ha⟩
  simpa only [hξ x hx,sub_zero] using hδ x hx'

lemma realPolynomialNorm_le_approx (b : HuangBump) (ha : 1≤huangMultiplierA b)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) (p : Polynomial ℝ) (δ : ℝ)
    (hδ : ∀ x∈Icc 0 (huangMultiplierA b),|p.eval x-ξ x|≤δ) :
    realPolynomialNorm p≤δ :=
  realPolynomialNorm_le_approx_flat b ha ξ (fun x hx => exceptionalTest_zero_below_one ξ hξ x hx.2) p δ hδ

end WP.V5.Spectral.CriticalMeanProof
