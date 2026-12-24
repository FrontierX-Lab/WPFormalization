import Papers.WP.Proof.Spectral.Supercritical.ComplexStarLowCount.ComplexStarLowCount

/-! Trial space of the subcubic cap stars in Corollary 18.4. Orthogonality
to the one root-weight direction costs at most one cap trial. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace WP.V5.DenseGeometry
open WP.V5.Spectral.ComplexStar WP.V5.Spectral.SupercriticalStar

/-- If the rate of every cap leaf is at most t, at least r−1 positive
star eigenvalues lie below t, for any positive root mass. -/
theorem complex_fixed_score_star_lower_count {r : ℕ} (m₀ : ℝ) (m κ : Fin r → ℝ)
    (h₀ : 0 < m₀) (hm : ∀ i, 0 < m i) (hκ : ∀ i, 0 < κ i)
    (t : ℝ) (ht : 0 ≤ t) (hRate : ∀ i, κ i ≤ t*m i) :
    r-1 ≤ starPositiveCount m₀ m κ t := by
  let eval (i : Option (Fin r)) : Module.Dual ℂ (Option (Fin r) → ℂ) := LinearMap.proj i
  let ψ : Module.Dual ℂ (Option (Fin r) → ℂ) :=
    ∑ i : Fin r, (m i : ℂ) • (eval (some i) - eval none)
  let V := LinearMap.ker ψ
  have hdim : r ≤ Module.finrank ℂ V := by
    have h := LinearMap.finrank_range_add_finrank_ker ψ
    have hle := Submodule.finrank_mono (le_top : LinearMap.range ψ ≤ ⊤)
    simp only [finrank_top,Module.finrank_self] at hle
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_option,Fintype.card_fin] at h
    change _ ≤ Module.finrank ℂ (LinearMap.ker ψ)
    omega
  have hRayleigh (a : Option (Fin r) → ℂ) (ha : a ∈ V) :
      complexStarEnergy κ a ≤ t*complexStarMass m₀ m a := by
    have hψ : ψ a = 0 := ha
    simp only [ψ,eval,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      LinearMap.proj_apply,smul_eq_mul] at hψ
    let x : Option (Fin r) → ℂ := fun v => a v-a none
    have hRe : m₀ * (x none).re + ∑ i, m i*(x (some i)).re = 0 := by
      have h := congrArg Complex.re hψ
      simpa [x,Complex.re_sum,Complex.mul_re] using h
    have hIm : m₀ * (x none).im + ∑ i, m i*(x (some i)).im = 0 := by
      have h := congrArg Complex.im hψ
      simpa [x,Complex.im_sum,Complex.mul_im] using h
    have hMass : complexStarMass m₀ m x ≤ complexStarMass m₀ m a := by
      have ha' : a = fun v => x v+a none := by
        funext v
        exact (sub_add_cancel (a v) (a none)).symm
      conv_rhs => rw [ha']
      rw [complexStarMass_parts,complexStarMass_parts]
      simp_rw [Complex.add_re,Complex.add_im]
      rw [starMass_add_constant m₀ m, starMass_add_constant m₀ m]
      rw [hRe,hIm]
      have hM := (totalMass_pos m₀ m h₀ (fun i => (hm i).le)).le
      nlinarith only [mul_nonneg hM (sq_nonneg (a none).re),
        mul_nonneg hM (sq_nonneg (a none).im)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hMass ht)
    unfold complexStarEnergy complexStarMass
    have hxn : x none = 0 := sub_self _
    simp only [hxn,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hRate i) (sq_nonneg _) |>.trans_eq (by ring)
  have h := (complex_star_positive_count_dimension m₀ m κ h₀ hm hκ t ht).1 V hRayleigh
  omega

end WP.V5.DenseGeometry
