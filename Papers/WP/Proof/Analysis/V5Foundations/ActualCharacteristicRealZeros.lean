import Papers.WP.Proof.Analysis.V5Foundations.ActualCharacteristicIntervals
/-! Full printed characteristic root counts and real simplicity for the
same actual kernel, with no extra zero-count or trace-field hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsCharacteristicZerosProof
open Set WP.Analysis

lemma actual_characteristic_real_derivative (Y t : ℝ)
    (hd : deriv (deformedSine Y) (t:ℂ)≠0) :
    deriv (fun s : ℝ => (K Y (((s^2-4*Y)/2:ℝ):ℂ)).re) t ≠ 0 := by
  have him : (deriv (deformedSine Y) (t:ℂ)).im=0 :=
    deriv_im_eq_zero_of_real_axis (deformedSine Y) (deformedSine_differentiable Y) (by
      intro s
      rw [deformedSine_ofReal]
      simpa only [K,rootKernel] using rootKernel_real Y ((s^2-4*Y)/2)) t
  have he : (fun s : ℝ => (deformedSine Y (s:ℂ)).re) =
      (fun s : ℝ => (K Y (((s^2-4*Y)/2:ℝ):ℂ)).re) := by
    funext s
    rw [deformedSine_ofReal]
  have hre := ((deformedSine_differentiable Y (t:ℂ)).hasDerivAt.real_of_complex).deriv
  rw [he] at hre
  intro hzero
  apply hd
  apply Complex.ext
  · simpa only [Complex.zero_re] using (hre.symm.trans hzero)
  · simpa only [Complex.zero_im] using him

theorem characteristic_real_zero_count_proved (Y : ℝ) (hY : Y ∈ Ioo 0 y₀) :
    (∃! t : ℝ, t ∈ Ioo (2*Real.sqrt Y) Real.pi ∧
      K Y (((t^2-4*Y)/2:ℝ):ℂ) = 0) ∧
    (∀ j : ℕ, 1 ≤ j →
      (∃! t : ℝ, t ∈ Ioo (2*(j:ℝ)*Real.pi) ((2*(j:ℝ)+1/2)*Real.pi) ∧
        K Y (((t^2-4*Y)/2:ℝ):ℂ) = 0) ∧
      (∃! t : ℝ, t ∈ Ioo ((2*(j:ℝ)+1/2)*Real.pi) ((2*(j:ℝ)+1)*Real.pi) ∧
        K Y (((t^2-4*Y)/2:ℝ):ℂ) = 0)) ∧
    (∀ t : ℝ, 2*Real.sqrt Y < t → K Y (((t^2-4*Y)/2:ℝ):ℂ) = 0 →
      deriv (fun s : ℝ => (K Y (((s^2-4*Y)/2:ℝ):ℂ)).re) t ≠ 0 ∧
      (t < Real.pi ∨ ∃ j : ℕ, 1 ≤ j ∧
        t ∈ Ioo (2*(j:ℝ)*Real.pi) ((2*(j:ℝ)+1)*Real.pi))) ∧
    (∀ z : ℝ, z ≤ 0 → K Y z ≠ 0) := by
  obtain ⟨u,_hm,hp,hu,hl,hz,hall,hsimple⟩ := actual_characteristic_catalog Y ⟨hY.1.le,hY.2⟩
  have href := actual_catalog_refinement Y hY u hu hl hall
  have root_eq := root_equal_catalog_slot Y u hu hl hall
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨u 0,⟨href.1,hz 0⟩,?_⟩
    intro t ht
    apply root_eq t 0 (by nlinarith [ht.1.1,Real.sqrt_nonneg Y]) ht.2
    · norm_num only [Nat.cast_zero,zero_add]
      nlinarith [ht.1.2,Real.pi_pos]
    · exact Or.inl rfl
  · intro j hj
    have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hmc : ((2*j-1:ℕ):ℝ)=2*(j:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*j)]
      push_cast
      ring
    constructor
    · refine ⟨u (2*j-1),⟨(href.2 j hj).1,hz (2*j-1)⟩,?_⟩
      intro t ht
      apply root_eq t (2*j-1) (by nlinarith [ht.1.1,Real.pi_pos]) ht.2
      · rw [hmc]
        linarith [ht.1.2]
      · exact Or.inr (by rw [hmc];nlinarith [ht.1.1,Real.pi_pos])
    · refine ⟨u (2*j),⟨(href.2 j hj).2,hz (2*j)⟩,?_⟩
      intro t ht
      apply root_eq t (2*j) (by nlinarith [ht.1.1,Real.pi_pos]) ht.2
      · push_cast
        nlinarith [ht.1.2,Real.pi_pos]
      · exact Or.inr (by push_cast;exact ht.1.1)
  · intro t ht htz
    have htpos : 0<t := by nlinarith [Real.sqrt_nonneg Y]
    obtain ⟨k,rfl⟩ := hall t htpos htz
    refine ⟨actual_characteristic_real_derivative Y (u k) (hsimple k),?_⟩
    by_cases hk : k=0
    · subst k
      exact Or.inl href.1.2
    · apply Or.inr
      rcases Nat.even_or_odd k with he|ho
      · obtain ⟨j,hj⟩ := he
        have hk2 : k=2*j := by omega
        have hj1 : 1 ≤ j := by omega
        rw [hk2]
        exact ⟨j,hj1,⟨by nlinarith [(href.2 j hj1).2.1,Real.pi_pos],(href.2 j hj1).2.2⟩⟩
      · obtain ⟨j,hj⟩ := ho
        have hk2 : k=2*(j+1)-1 := by omega
        rw [hk2]
        exact ⟨j+1,by omega,⟨(href.2 (j+1) (by omega)).1.1,
          by nlinarith [(href.2 (j+1) (by omega)).1.2,Real.pi_pos]⟩⟩
  · intro z hz0 hzero
    have hpos := K_nonpositive_re_pos Y z hY.2 hz0
    rw [hzero,Complex.zero_re] at hpos
    exact lt_irrefl _ hpos

end WP.V5.FoundationsCharacteristicZerosProof
