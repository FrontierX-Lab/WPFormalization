import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallFlatDifference
import Papers.WP.Proof.Analysis.Painleve.NativeLaplaceWatsonCone

/-! The independently constructed canonical native solution realizes the
original Borel polynomial on every closed right cone. No universal equality
with an arbitrary NativeSmall solution is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeAsymptotic
open Set WP.Analysis.PainleveBorel WP.External.PainleveAnalytic

theorem canonical_native_right_watson (N : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hεpi : ε < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ t φ : ℝ, R ≤ t → |φ| ≤ Real.pi / 2 - ε →
      ‖actualNativeSolution .lower (ray φ t) - nativeTaylorPolynomial N (ray φ t)‖ ≤
        C * Real.rpow t (-((N + 1 : ℕ) : ℝ)) := by
  have hd : 0 < ε / 2 := half_pos hε
  have hdpi : ε / 2 < Real.pi := by linarith [Real.pi_pos]
  let u : SignedLaplaceRay 1 := ⟨Complex.exp (Complex.I * ((ε / 2 : ℝ) : ℂ)),
    complexPhase_norm _, by simpa using
      signed_small_phase_positive (by norm_num : |(1 : ℝ)| = 1) hd hdpi⟩
  have hre : 0 ≤ u.val.re := by
    simpa only [u, one_mul] using (signed_small_phase_re_pos
      (by norm_num : |(1 : ℝ)| = 1) hd (by linarith)).le
  have hc : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi hd hdpi
  obtain ⟨C,R,hC,hR,hb⟩ := nativeLaplace_uniform_cone_watson N u.property.1
    (signedLaplaceRay_im_ne_zero u) hc
  refine ⟨C,R,hC,hR,?_⟩
  intro t φ ht hφ
  have hprod : Real.sin (ε / 2) * t ≤ (ray φ t * u.val).re := by
    simpa only [u, one_mul, mul_comm] using
      ray_small_phase_product_re_lower (by norm_num : |(1 : ℝ)| = 1) hε hφ (hR.le.trans ht)
  obtain ⟨hdom,he⟩ := hb t ht (ray φ t) hprod
  have hp : ray φ t ∈ principalLaplaceDomain 1 :=
    mem_iUnion.mpr ⟨⟨u,hre⟩,hdom⟩
  have hcanon : actualNativeSolution .lower (ray φ t) = gluedNativeLaplace 1 (ray φ t) := by
    have h := actualNativeSolution_eq_laplace .lower
    simp only [sideSign, neg_neg] at h
    exact h hp
  rw [hcanon, gluedNativeLaplace_eq_on_ray (by norm_num : |(1 : ℝ)| = 1) u hdom]
  exact he

theorem canonical_native_cone_watson (N : ℕ) :
    ConeDecay (N + 1) (fun z => actualNativeSolution .lower z - nativeTaylorPolynomial N z) := by
  intro c hc _hc1
  obtain ⟨ε,hε,hεπ,hm⟩ := rightCone_margin hc
  obtain ⟨C,R,hC,hR,hb⟩ := canonical_native_right_watson N ε hε (by linarith)
  refine ⟨C,R,hC,hR,?_⟩
  intro z hz hzcone
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hR.trans_le hz)
  have harg := rightCone_arg_bound hz0 hzcone
  have hh := hb ‖z‖ z.arg hz (by linarith)
  rw [← complex_polar z] at hh
  refine hh.trans_eq ?_
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast, div_eq_mul_inv]

lemma nativeTaylorPolynomial_cone_analytic (N : ℕ) :
    ConeAnalytic (fun z => nativeTaylorPolynomial N z) := by
  intro c _hc _hc1
  refine ⟨1,by norm_num,?_⟩
  intro z hz _hzcone
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  unfold nativeTaylorPolynomial
  apply Finset.analyticAt_fun_sum
  intro n _hn
  exact (analyticAt_const.mul analyticAt_const).div (analyticAt_id.pow (n + 1))
    (pow_ne_zero _ hz0)

end WP.Analysis.PainleveNativeAsymptotic
