import Papers.WP.Proof.HigherOrder.V5GaussianNormalizerQuadratic

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_endpoint_square_of_close (a : ℝ) (z : ℂ) (hz : ‖z-(a:ℂ)‖ ≤ |a|/8) :
    a^2/2 ≤ (z^2).re := by
  have hre : |z.re-a| ≤ |a|/8 := by
    simpa only [Complex.sub_re,Complex.ofReal_re] using (Complex.abs_re_le_norm (z-(a:ℂ))).trans hz
  have him : |z.im| ≤ |a|/8 := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (Complex.abs_im_le_norm (z-(a:ℂ))).trans hz
  have htri : |a| ≤ |z.re-a|+|z.re| := by
    simpa only [sub_add_cancel,abs_sub_comm] using abs_add_le (a-z.re) z.re
  have hlower : 7*|a|/8 ≤ |z.re| := by linarith only [hre,htri]
  have hR := mul_self_le_mul_self (show 0 ≤ 7*|a|/8 by positivity) hlower
  have hI := mul_self_le_mul_self (abs_nonneg z.im) him
  simp only [←pow_two,sq_abs] at hR hI
  simp only [pow_two,Complex.mul_re]
  nlinarith only [hR,hI,sq_abs a]

lemma gaussian_connector_square_bounds (τ : ℝ) (hτ : 0 < τ) (wm wp : ℂ)
    (hm : ‖wm+(τ:ℂ)‖ ≤ τ/8) (hp : ‖wp-(τ:ℂ)‖ ≤ τ/8) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    τ^2/2 ≤ ((-(τ:ℂ)+(t:ℂ)*(wm+(τ:ℂ)))^2).re ∧
      τ^2/2 ≤ ((wp+(t:ℂ)*((τ:ℂ)-wp))^2).re := by
  have hmclose : ‖(-(τ:ℂ)+(t:ℂ)*(wm+(τ:ℂ)))-((-τ:ℝ):ℂ)‖ ≤ |-τ|/8 := by
    have he : (-(τ:ℂ)+(t:ℂ)*(wm+(τ:ℂ)))-((-τ:ℝ):ℂ)=(t:ℂ)*(wm+(τ:ℂ)) := by push_cast;ring
    rw [he,norm_mul,Complex.norm_of_nonneg ht.1,abs_neg,abs_of_pos hτ]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hm
  have hpclose : ‖(wp+(t:ℂ)*((τ:ℂ)-wp))-(τ:ℂ)‖ ≤ |τ|/8 := by
    have he : (wp+(t:ℂ)*((τ:ℂ)-wp))-(τ:ℂ)=((1-t:ℝ):ℂ)*(wp-(τ:ℂ)) := by push_cast;ring
    rw [he,norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr ht.2),abs_of_pos hτ]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht.1])).trans hp
  exact ⟨by simpa only [neg_sq] using gaussian_endpoint_square_of_close (-τ) _ hmclose,
    gaussian_endpoint_square_of_close τ _ hpclose⟩

/-- Every sufficiently small cutoff has the literal source endpoint/connector
geometry, with one common quadratic constant independent of Y and cutoff. -/
lemma gaussian_normalizer_endpoint_geometry (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (τ : ℝ) (hτ : 0 < τ) (hτr : τ ≤ D.radius/32) :
    τ < D.radius ∧ ∀ Y ∈ D.domain,
      (∀ u : ℂ, ‖u‖ ≤ τ → ‖gaussianNormalizingW D.phase (Y,u)‖ < 2*D.radius) ∧
      ‖gaussianNormalizingW D.phase (Y,(τ:ℂ))-(τ:ℂ)‖ ≤ (2/D.radius)*τ^2 ∧
      ‖gaussianNormalizingW D.phase (Y,-(τ:ℂ))+(τ:ℂ)‖ ≤ (2/D.radius)*τ^2 ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        ((-(τ:ℂ)+(t:ℂ)*(gaussianNormalizingW D.phase (Y,-(τ:ℂ))+(τ:ℂ)))^2).re ≥ τ^2/2 ∧
        ((gaussianNormalizingW D.phase (Y,(τ:ℂ))+
          (t:ℂ)*((τ:ℂ)-gaussianNormalizingW D.phase (Y,(τ:ℂ))))^2).re ≥ τ^2/2 := by
  have hr := D.radius_pos
  have hτlt : τ < D.radius := by linarith only [hτr,hr]
  have hsmall : (2/D.radius)*τ^2 ≤ τ/8 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
    have he : (2/D.radius)*τ^2*8=(16*τ/D.radius)*τ := by ring
    rw [he]
    have hf : 16*τ/D.radius ≤ 1 := (div_le_one hr).mpr (by linarith only [hτr,hr])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hf hτ.le
  refine ⟨hτlt,?_⟩
  intro Y hY
  have hp := gaussian_normalizer_quadratic_displacement p Ω U S Bc Yc ν D hgeo Y hY (τ:ℂ)
    (by rw [Complex.norm_of_nonneg hτ.le];exact hτlt.le)
  have hm := gaussian_normalizer_quadratic_displacement p Ω U S Bc Yc ν D hgeo Y hY (-(τ:ℂ))
    (by rw [norm_neg,Complex.norm_of_nonneg hτ.le];exact hτlt.le)
  rw [Complex.norm_of_nonneg hτ.le] at hp
  rw [norm_neg,Complex.norm_of_nonneg hτ.le,sub_neg_eq_add] at hm
  refine ⟨?_,hp,hm,?_⟩
  · intro u hu
    have hu4 : ‖u‖ < 4*D.radius := hu.trans_lt (by linarith only [hτlt,hr])
    exact lt_of_le_of_lt (hgeo Y hY u hu4).2.1 (by linarith only [hu,hτlt])
  · intro t ht
    exact gaussian_connector_square_bounds τ hτ _ _ (hm.trans hsmall) (hp.trans hsmall) t ht

end WP.HigherOrder.V5
