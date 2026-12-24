import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicStokesJumps

/-! The exact full-turn factor and five consecutive actual Stokes jumps. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Filter Set
open PainleveInfinityActual PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise

private lemma fullTurn_factors_inverse :
    (I • sigma1) * ((-I) • sigma1) = 1 ∧ ((-I) • sigma1) * (I • sigma1) = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma1, Matrix.mul_apply, Fin.sum_univ_two, I_mul_I]

private lemma spectralConeRay_full_turn (r θ : ℝ) :
    spectralConeRay r (θ + 2 * Real.pi) = spectralConeRay r θ := by
  unfold spectralConeRay
  push_cast
  rw [mul_add, exp_add, show I * (2 * (Real.pi : ℂ)) =
      (Real.pi : ℂ) * I + (Real.pi : ℂ) * I by ring, exp_add, exp_pi_mul_I]
  norm_num

private lemma liftedSpectralGaugeInv_full_turn {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    liftedSpectralGaugeInv r (θ + 2 * Real.pi) = ((-I) • sigma1) * liftedSpectralGaugeInv r θ := by
  let G := liftedSpectralGauge r θ
  let Gi := liftedSpectralGaugeInv r θ
  let H := liftedSpectralGauge r (θ + 2 * Real.pi)
  let Hi := liftedSpectralGaugeInv r (θ + 2 * Real.pi)
  let J : Mat2 := I • sigma1
  let K : Mat2 := (-I) • sigma1
  have hG : G * Gi = 1 := (liftedSpectralGaugeInverse hr θ).2
  have hH : Hi * H = 1 := (liftedSpectralGaugeInverse hr (θ + 2 * Real.pi)).1
  have hfull : H = G * J := liftedSpectralGauge_full_turn r θ
  have hright : H * (K * Gi) = 1 := by
    have hJK : J * K = 1 := fullTurn_factors_inverse.1
    rw [hfull, mul_assoc, ← mul_assoc J K Gi, hJK, one_mul, hG]
  change Hi = K * Gi
  calc
    _ = Hi * (H * (K * Gi)) := by rw [hright, mul_one]
    _ = (Hi * H) * (K * Gi) := (mul_assoc _ _ _).symm
    _ = _ := by rw [hH, one_mul]

private lemma phaseDiagonal_mul_fullTurn_inverse (w : ℂ) :
    phaseDiagonal w * ((-I) • sigma1) = ((-I) • sigma1) * phaseDiagonal (-w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseDiagonal, sigma1, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The standard lifted full-turn comparison on the same actual entire
frame, with the phase reversal under its literal matrix. -/
theorem liftedFrameNormalization_full_turn (F : ℂ → Mat2) (x : ℂ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    liftedFrameNormalization (fun lam => F lam * ((-I) • sigma1)) x r θ =
      (I • sigma1) * liftedFrameNormalization F x r (θ + 2 * Real.pi) * ((-I) • sigma1) := by
  let Gi := liftedSpectralGaugeInv r θ
  let w := liftedSpectralPhase x r θ
  let J : Mat2 := I • sigma1
  let K : Mat2 := (-I) • sigma1
  let T := F (spectralConeRay r θ)
  unfold liftedFrameNormalization
  rw [spectralConeRay_full_turn, liftedSpectralPhase_full_turn, liftedSpectralGaugeInv_full_turn hr,
    neg_neg]
  change Gi * (T * K) * phaseDiagonal (-w) =
    J * (K * Gi * T * phaseDiagonal w) * K
  have hJK : J * K = 1 := fullTurn_factors_inverse.1
  have hd : phaseDiagonal w * K = K * phaseDiagonal (-w) := phaseDiagonal_mul_fullTurn_inverse w
  rw [← mul_assoc, ← mul_assoc J, ← mul_assoc J, ← mul_assoc J, hJK, one_mul]
  rw [mul_assoc (Gi * T), ← hd, ← mul_assoc]

private lemma kapaevSpectralAngle_previous_turn (j : ℤ) :
    kapaevSpectralAngle (-(j - 5)) = kapaevSpectralAngle (-j) + 2 * Real.pi := by
  unfold kapaevSpectralAngle
  push_cast
  ring

/-- The actual upper frame after five successive rays differs by the
original full-turn right factor, on the same entire spectral plane. -/
theorem actualCyclicUpperFrame_previous_turn (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (lam : ℂ) :
    actualCyclicUpperFrame (j - 5) x lam = actualCyclicUpperFrame j x lam * (I • sigma1) := by
  let F := actualCyclicUpperFrame j x
  let G := actualCyclicUpperFrame (j - 5) x
  let J : Mat2 := I • sigma1
  let K : Mat2 := (-I) • sigma1
  have hF := actualCyclicUpperFrame_hasDerivAt j hx
  have hG (z : ℂ) : HasDerivAt (fun u => G u * K) (actualLaxA 0 z x * (G z * K)) z := by
    apply (mat2_hasDerivAt_mul (actualCyclicUpperFrame_hasDerivAt (j - 5) hx z)
      (hasDerivAt_const z K)).congr_deriv
    simp only [G, mul_zero, add_zero, mul_assoc]
  have hd (z : ℂ) : (F z).det = -1 := (actualCyclicFrames_det j x z).1
  have hlim {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * Real.pi / 5)) :
      let a := φ + kapaevSpectralAngle (-j)
      Tendsto (fun t : ℝ => liftedFrameNormalization F x (t ^ 2) a) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => liftedFrameNormalization (fun u => G u * K) x (t ^ 2) a)
        atTop (𝓝 1) := by
    let a := φ + kapaevSpectralAngle (-j)
    have ha : φ + kapaevSpectralAngle (-(j - 5)) = a + 2 * Real.pi := by
      rw [kapaevSpectralAngle_previous_turn, ← add_assoc]
    have ht : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    refine ⟨(actualCyclicFrame_identity_limits j hx hφ).1.comp ht, ?_⟩
    have h₀ := (actualCyclicFrame_identity_limits (j - 5) hx hφ).1.comp ht
    change Tendsto (fun t : ℝ => liftedFrameNormalization G x (t ^ 2)
      (φ + kapaevSpectralAngle (-(j - 5)))) atTop (𝓝 1) at h₀
    rw [ha] at h₀
    have hj : Tendsto (fun _ : ℝ => J) atTop (𝓝 J) := tendsto_const_nhds
    have hk : Tendsto (fun _ : ℝ => K) atTop (𝓝 K) := tendsto_const_nhds
    have h := (hj.mul h₀).mul hk
    have hJK : J * K = 1 := fullTurn_factors_inverse.1
    rw [mul_one, hJK] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t hpos
    exact (liftedFrameNormalization_full_turn G x (sq_pos_of_pos hpos) a).symm
  have h := congrFun (actualEntireFrames_eq_of_shifted_upper_sector j x hF hG hd hlim) lam
  have hKJ : K * J = 1 := fullTurn_factors_inverse.2
  have hh := congrArg (fun A : Mat2 => A * J) h
  change F lam * J = (G lam * K) * J at hh
  rw [mul_assoc, hKJ, mul_one] at hh
  exact hh.symm

/-- The same actual Stokes jumps satisfy the full-turn monodromy product. -/
theorem actualCyclicStokesJump_five_product (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) :
    actualCyclicStokesJump (j - 1) x * actualCyclicStokesJump (j - 2) x *
      actualCyclicStokesJump (j - 3) x * actualCyclicStokesJump (j - 4) x *
      actualCyclicStokesJump (j - 5) x = I • sigma1 := by
  let F := fun k => actualCyclicUpperFrame k x 0
  let S := fun k => actualCyclicStokesJump k x
  have h (n : ℤ) : F (n - 1) = F n * S (n - 1) := by
    have h := actualCyclicUpperFrame_eq_next_mul_jump (n - 1) hx 0
    rw [sub_add_cancel] at h
    exact h
  have h₁ : F (j - 1) = F j * S (j - 1) := h j
  have h₂ : F (j - 2) = F (j - 1) * S (j - 2) := by
    simpa only [show j - 1 - 1 = j - 2 by ring] using h (j - 1)
  have h₃ : F (j - 3) = F (j - 2) * S (j - 3) := by
    simpa only [show j - 2 - 1 = j - 3 by ring] using h (j - 2)
  have h₄ : F (j - 4) = F (j - 3) * S (j - 4) := by
    simpa only [show j - 3 - 1 = j - 4 by ring] using h (j - 3)
  have h₅ : F (j - 5) = F (j - 4) * S (j - 5) := by
    simpa only [show j - 4 - 1 = j - 5 by ring] using h (j - 4)
  have hprod : F (j - 5) = F j *
      (S (j - 1) * S (j - 2) * S (j - 3) * S (j - 4) * S (j - 5)) := by
    rw [h₅, h₄, h₃, h₂, h₁]
    simp only [mul_assoc]
  have hturn : F (j - 5) = F j * (I • sigma1) :=
    actualCyclicUpperFrame_previous_turn j hx 0
  have hd : Matrix.det (F j) = -1 := (actualCyclicFrames_det j x 0).1
  have hinv : (-Matrix.adjugate (F j)) * F j = 1 := by
    rw [neg_mul, Matrix.adjugate_mul, hd]
    simp
  have hc := congrArg (fun T : Mat2 => (-Matrix.adjugate (F j)) * T) (hprod.symm.trans hturn)
  simpa only [← mul_assoc, hinv, one_mul, S] using hc

/-- The multiplier of the original frame transition at its lifted ray. -/
def actualCyclicStokesMultiplier (j : ℤ) (x : ℂ) : ℂ :=
  -actualLowerConnectionEntry j (kapaevRotation (-j) * x)

private lemma actualCyclicStokesJump_eq_upper {j : ℤ} {x : ℂ} (h : kapaevPhaseSign (-j) = -1) :
    actualCyclicStokesJump j x = upperStokes (actualCyclicStokesMultiplier j x) := by
  rcases actualCyclicStokesJump_triangular j x with ⟨hs, _⟩ | ⟨_, hc⟩
  · rw [h] at hs
    norm_num at hs
  · exact hc

private lemma actualCyclicStokesJump_eq_lower {j : ℤ} {x : ℂ} (h : kapaevPhaseSign (-j) = 1) :
    actualCyclicStokesJump j x = lowerStokes (actualCyclicStokesMultiplier j x) := by
  rcases actualCyclicStokesJump_triangular j x with ⟨_, hc⟩ | ⟨hs, _⟩
  · exact hc
  · rw [h] at hs
    norm_num at hs

/-- The two neighboring vanishing multipliers force the other three on
the same actual spectral frames, by the proved full-turn product. -/
theorem actualCyclicStokesMultiplier_of_adjacent_zero {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0)
    (h₄ : actualCyclicStokesMultiplier (-4) x = 0)
    (h₅ : actualCyclicStokesMultiplier (-5) x = 0) :
    actualCyclicStokesMultiplier (-1) x = I ∧
      actualCyclicStokesMultiplier (-2) x = I ∧
      actualCyclicStokesMultiplier (-3) x = I := by
  apply degenerateStokesProduct
  have h := actualCyclicStokesJump_five_product 0 hx
  simp only [zero_sub] at h
  rw [actualCyclicStokesJump_eq_upper (j := -1) (by norm_num [kapaevPhaseSign_eq]),
    actualCyclicStokesJump_eq_lower (j := -2) (by norm_num [kapaevPhaseSign_eq]),
    actualCyclicStokesJump_eq_upper (j := -3) (by norm_num [kapaevPhaseSign_eq]),
    actualCyclicStokesJump_eq_lower (j := -4) (by norm_num [kapaevPhaseSign_eq]),
    actualCyclicStokesJump_eq_upper (j := -5) (by norm_num [kapaevPhaseSign_eq]), h₄, h₅] at h
  exact h

end WP.Analysis.PainleveKapaevActual
