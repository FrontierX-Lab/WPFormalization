import Mathlib

noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma positive_complex_square_branch (J : ℝ → ℂ) (R : ℝ)
    (hJ : ContinuousOn J (Icc (0:ℝ) R)) (hJ0 : J 0=1)
    (hSq : ∀ ν ∈ Ioc (0:ℝ) R, 0 < ((J ν)^2).re) :
    ∀ ν ∈ Icc (0:ℝ) R, 0 < (J ν).re := by
  intro ν hν
  by_contra hn
  have hneg : (J ν).re ≤ 0 := le_of_not_gt hn
  have hc : ContinuousOn (fun t => (J t).re) (Icc (0:ℝ) ν) :=
    (Complex.continuous_re.comp_continuousOn hJ).mono (Icc_subset_Icc le_rfl hν.2)
  have hzero : 0 ∈ Icc (J ν).re (J 0).re := by rw [hJ0,Complex.one_re]; exact ⟨hneg,by norm_num⟩
  obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc' hν.1 hc hzero
  change (J t).re=0 at ht0
  have htne : t ≠ 0 := by
    intro he
    rw [he,hJ0,Complex.one_re] at ht0
    norm_num at ht0
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
  have hs := hSq t ⟨htp,ht.2.trans hν.2⟩
  simp only [pow_two,Complex.mul_re,ht0,zero_mul,zero_sub] at hs
  nlinarith only [hs,sq_nonneg (J t).im]

end WP.HigherOrder.V5
