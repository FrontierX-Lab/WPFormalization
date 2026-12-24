import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentCoefficientError
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentResidualNorm
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentLinearCoefficient

/-! The nonlinear part of the actual five-component coefficient is smaller than its saddle term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter
open scoped NNReal Topology Matrix.Norms.Elementwise

private def saddleHalfDecay (a : ℝ) : ℝ := Real.exp (-(24 / 5 : ℝ) * saddleScale a)

private lemma sqrt_le_scale {a : ℝ} (ha : 1 ≤ a) : Real.sqrt a ≤ a := by
  have hA := zero_lt_one.trans_le ha
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hA.le).mp
  rw [Real.sq_sqrt hA.le]
  nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr ha)]

private lemma correction_norm_le_of_reserved_denominator {a ρ Q L : ℝ}
    (h : KapaevMixedContourScale a ρ) (u w : KapaevFiveComponentMatrixDensity ρ)
    {q : ℝ≥0} (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) q)
    (hq : (q : ℝ) ≤ Q / a ^ 2) (hL : ‖w‖ ≤ L / a ^ 2)
    (hD : kapaevFiveComponentBound ρ * (2 * (Q / a ^ 2)) ≤ 1 / 2)
    (hu : u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw)) :
    ‖u‖ ≤ (2 * kapaevFiveComponentBound ρ * L) / a ^ 2 := by
  let M := kapaevFiveComponentBound ρ
  have hM : 0 ≤ M := kapaevFiveComponentBound_nonneg h.positiveRadius
  have hN := (norm_kapaevFiveComponentMatrixBoundary_lower_le h (w + mulKapaevFiveComponentJump u w hw)).trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add hL (norm_mulKapaevFiveComponentJump_le u w hw))) hM)
  rw [← hu] at hN
  have hQ : M * (2 * (q : ℝ)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by norm_num)) hM).trans hD
  have hQ' := mul_le_mul_of_nonneg_right hQ (norm_nonneg u)
  change ‖u‖ ≤ (2 * M * L) / a ^ 2
  change ‖u‖ ≤ M * (L / a ^ 2 + 2 * (q : ℝ) * ‖u‖) at hN
  calc
    _ ≤ 2 * (M * (L / a ^ 2)) := by linarith only [hN, hQ']
    _ = _ := by ring

private lemma saddle_multiplier_bound_eq (a : ℝ) (σ : ℂ) :
    (kapaevSaddleMultiplierResidualBound a σ : ℝ) =
      (3 * Real.sqrt 3 * ‖σ‖) * Real.sqrt a * saddleHalfDecay a := by
  change 3 * Real.sqrt (3 * a) * ‖σ‖ * _ = _
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  unfold saddleHalfDecay
  ring

private lemma saddle_change_norm_le {a ρ L D Q : ℝ}
    (h : KapaevMixedContourScale a ρ) (u v w z : KapaevFiveComponentMatrixDensity ρ)
    {qw qz qd : ℝ≥0} (hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) qw)
    (hz : ∀ i j, KapaevFiveComponentJumpBound (z i j) qz)
    (hd : ∀ i j, KapaevFiveComponentJumpBound ((w - z) i j) qd)
    (hSaddle : ∀ i j, ((w - z) i j).1.1 = 0 ∧ ((w - z) i j).2 = 0)
    (hsmall : kapaevFiveComponentBound ρ * (2 * (qw : ℝ)) ≤ 1 / 2)
    (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (hvN : ‖v‖ ≤ L / a ^ 2) (hdN : ‖w - z‖ ≤ D * saddleHalfDecay a)
    (hqd : (qd : ℝ) = Q * Real.sqrt a * saddleHalfDecay a)
    (hu : u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw))
    (hv : v = kapaevFiveComponentMatrixBoundary h false (z + mulKapaevFiveComponentJump v z hz)) :
    ‖u - v‖ ≤ (2 * kapaevFiveComponentSaddleOnlyBound * (D + 2 * Q * L)) * saddleHalfDecay a ^ 2 := by
  let E := saddleHalfDecay a
  let B := kapaevFiveComponentSaddleOnlyBound
  let den := 1 - kapaevFiveComponentBound ρ * (2 * (qw : ℝ))
  have hB := kapaevFiveComponentSaddleOnlyBound_nonneg
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hden : 1 / 2 ≤ den := by dsimp only [den]; linarith only [hsmall]
  have hS := norm_kapaevFiveComponentCorrection_difference_saddleOnly_le h u v w z hw hz hd hSaddle
    (lt_of_le_of_lt hsmall (by norm_num)) hu hv
  have hA := h.positiveScale
  have hs : Real.sqrt a / a ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
    rw [one_mul]
    exact (sqrt_le_scale h.large).trans (by nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr h.large)])
  have hGain : 2 * (qd : ℝ) * ‖v‖ ≤ (2 * Q * L) * E := calc
    _ ≤ 2 * (qd : ℝ) * (L / a ^ 2) := mul_le_mul_of_nonneg_left hvN (by positivity)
    _ = ((2 * Q * L) * E) * (Real.sqrt a / a ^ 2) := by rw [hqd]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs
  change ‖u - v‖ ≤ (2 * B * (D + 2 * Q * L)) * E ^ 2
  calc
    _ ≤ B * (E * (‖w - z‖ + 2 * (qd : ℝ) * ‖v‖)) / den := hS
    _ ≤ B * (E * (‖w - z‖ + 2 * (qd : ℝ) * ‖v‖)) / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ ≤ B * (E * (D * E + (2 * Q * L) * E)) / (1 / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hdN hGain) hE) hB) (by norm_num)
    _ = _ := by ring

private lemma nonlinear_bound_by_inverse_scale {a B C L D Q W : ℝ} (ha : 0 < a) :
    (B * a) * (2 * (W / a ^ 2) * (D * saddleHalfDecay a ^ 2)) +
        C * Real.sqrt a * saddleHalfDecay a *
          (2 * (Q * Real.sqrt a * saddleHalfDecay a) * (L / a ^ 2)) =
      ((2 * B * W * D + 2 * C * Q * L) / a) * saddleHalfDecay a ^ 2 := by
  calc
    _ = ((2 * B * W * D) / a + (2 * C * Q * L * (Real.sqrt a) ^ 2) / a ^ 2) *
        saddleHalfDecay a ^ 2 := by field_simp [ha.ne']
    _ = _ := by rw [Real.sq_sqrt ha.le]; field_simp [ha.ne']

/-- At fixed matching radius both exact corrections have the same leading saddle difference. -/
theorem eventually_kapaevFiveComponentNonlinearCoefficient_difference_bound {ρ : ℝ}
    (hρ : 0 < ρ) (σ τ : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a : ℝ in atTop, ∀ (h : KapaevMixedContourScale a ρ),
      ∃ (qw qz : ℝ≥0)
        (hw : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h σ i j) qw)
        (hz : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h τ i j) qz),
        kapaevFiveComponentBound ρ * (2 * (qw : ℝ)) < 1 ∧
        kapaevFiveComponentBound ρ * (2 * (qz : ℝ)) < 1 ∧
        ∀ (u v : KapaevFiveComponentMatrixDensity ρ),
          (u = kapaevFiveComponentMatrixBoundary h false (kapaevFiveComponentResidualDensity h σ +
            mulKapaevFiveComponentJump u (kapaevFiveComponentResidualDensity h σ) hw)) →
          (v = kapaevFiveComponentMatrixBoundary h false (kapaevFiveComponentResidualDensity h τ +
            mulKapaevFiveComponentJump v (kapaevFiveComponentResidualDensity h τ) hz)) → ∀ i j,
          ‖kapaevFiveComponentCauchyCoefficient a ρ
                (mulKapaevFiveComponentJump u (kapaevFiveComponentResidualDensity h σ) hw i j) -
            kapaevFiveComponentCauchyCoefficient a ρ
                (mulKapaevFiveComponentJump v (kapaevFiveComponentResidualDensity h τ) hz i j)‖ ≤
            (K / a) * saddleHalfDecay a ^ 2 := by
  obtain ⟨W, hW, hWSup⟩ := exists_kapaevFiveComponentResidualDensity_quadratic_bound hρ σ
  obtain ⟨Z, hZ, hZSup⟩ := exists_kapaevFiveComponentResidualDensity_quadratic_bound hρ τ
  obtain ⟨L, hL, hZL2⟩ := exists_norm_kapaevFiveComponentResidualDensity_quadratic_le hρ τ
  obtain ⟨D, hD, hDL2⟩ := exists_norm_kapaevFiveComponentResidualDifference_gaussian_le
  obtain ⟨B, hB, hCoef⟩ := exists_kapaevFiveComponentCoefficientBound_le ρ hρ
  obtain ⟨C, hC, hNonlin⟩ := exists_norm_kapaevFiveComponentNonlinearCoefficient_sub_le
  let A := kapaevFiveComponentBound ρ
  have hA : 0 ≤ A := kapaevFiveComponentBound_nonneg hρ
  let Q := 3 * Real.sqrt 3 * ‖σ - τ‖
  let d := D * ‖σ - τ‖
  let l := 2 * A * L
  let c := 2 * kapaevFiveComponentSaddleOnlyBound * (d + 2 * Q * l)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hl : 0 ≤ l := by dsimp only [l]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity [kapaevFiveComponentSaddleOnlyBound_nonneg]
  refine ⟨2 * B * W * c + 2 * C * Q * l, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * A * W), eventually_ge_atTop (4 * A * Z)] with a haW haZ
  intro h
  let w := kapaevFiveComponentResidualDensity h σ
  let z := kapaevFiveComponentResidualDensity h τ
  let qw : ℝ≥0 := ⟨W / a ^ 2, div_nonneg hW (sq_nonneg _)⟩
  let qz : ℝ≥0 := ⟨Z / a ^ 2, div_nonneg hZ (sq_nonneg _)⟩
  let qd := kapaevSaddleMultiplierResidualBound a (σ - τ)
  have hw : ∀ i j, KapaevFiveComponentJumpBound (w i j) qw := hWSup h
  have hz : ∀ i j, KapaevFiveComponentJumpBound (z i j) qz := hZSup h
  have hδ : ∀ i j, KapaevFiveComponentJumpBound ((w - z) i j) qd :=
    kapaevFiveComponentResidualDifference_jumpBound h σ τ
  have hS i j : ((w - z) i j).1.1 = 0 ∧ ((w - z) i j).2 = 0 := by
    change (w i j - z i j).1.1 = 0 ∧ (w i j - z i j).2 = 0
    rw [show w i j - z i j = (((0, 0, 0),
      kapaevVariableSaddleResidualDensity h.large (σ - τ) i j), 0) from
        kapaevFiveComponentResidualDensity_sub h σ τ i j]
    exact ⟨rfl, rfl⟩
  have haSq : a ≤ a ^ 2 := by
    nlinarith only [mul_nonneg h.positiveScale.le (sub_nonneg.mpr h.large)]
  have hThreshold {X : ℝ} (hX : 4 * A * X ≤ a) : A * (2 * (X / a ^ 2)) ≤ 1 / 2 := by
    have hT := hX.trans haSq
    rw [show A * (2 * (X / a ^ 2)) = (2 * A * X) / a ^ 2 by ring]
    exact (div_le_iff₀ (sq_pos_of_pos h.positiveScale)).mpr (by linarith only [hT])
  have hSmallW : A * (2 * (qw : ℝ)) ≤ 1 / 2 := hThreshold haW
  have hSmallZ : A * (2 * (qz : ℝ)) ≤ 1 / 2 := hThreshold haZ
  refine ⟨qw, qz, hw, hz, hSmallW.trans_lt (by norm_num), hSmallZ.trans_lt (by norm_num), ?_⟩
  intro u v hu hv i j
  change u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw) at hu
  change v = kapaevFiveComponentMatrixBoundary h false (z + mulKapaevFiveComponentJump v z hz) at hv
  have hvN : ‖v‖ ≤ l / a ^ 2 := correction_norm_le_of_reserved_denominator h v z hz le_rfl
    (hZL2 h) hSmallZ hv
  have hqd : (qd : ℝ) = Q * Real.sqrt a * saddleHalfDecay a :=
    saddle_multiplier_bound_eq a (σ - τ)
  have hdN : ‖w - z‖ ≤ d * saddleHalfDecay a := hDL2 h σ τ
  have hUV : ‖u - v‖ ≤ c * saddleHalfDecay a ^ 2 :=
    saddle_change_norm_le h u v w z hw hz hδ hS hSmallW hl hQ hvN hdN hqd hu hv
  change ‖kapaevFiveComponentCauchyCoefficient a ρ (mulKapaevFiveComponentJump u w hw i j) -
    kapaevFiveComponentCauchyCoefficient a ρ (mulKapaevFiveComponentJump v z hz i j)‖ ≤ _
  refine (hNonlin h u v w z hw hz hδ hS i j).trans ?_
  rw [hqd]
  have hDecay : 0 ≤ saddleHalfDecay a := (Real.exp_pos _).le
  have hQv : 0 ≤ 2 * (Q * Real.sqrt a * saddleHalfDecay a) := by positivity
  have hC' : 0 ≤ C * Real.sqrt a * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by positivity
  refine (add_le_add (mul_le_mul (hCoef h) (mul_le_mul_of_nonneg_left hUV (by positivity))
      (by positivity) (mul_nonneg hB h.positiveScale.le))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvN hQv) hC')).trans_eq ?_
  exact nonlinear_bound_by_inverse_scale h.positiveScale

lemma norm_weighted_saddleRemainder_le {a K : ℝ} (ha : 0 < a)
    (e : ℂ) (he : ‖e‖ ≤ (K / a) * saddleHalfDecay a ^ 2) :
    ‖(Real.rpow a (1 / 4 : ℝ) : ℂ) * exp (-2 * kapaevG a a) * e‖ ≤
      K * Real.rpow a (-(3 / 4) : ℝ) := by
  have hE : ‖exp (-2 * kapaevG a a)‖ * saddleHalfDecay a ^ 2 = 1 := by
    rw [Complex.norm_exp, kapaevG_saddle ha, saddleHalfDecay, pow_two, ← Real.exp_add,
      ← Real.exp_add]
    rw [show ((-2 : ℂ) * (↑(-(24 / 5 : ℝ) * saddleScale a) : ℂ)).re +
      (-(24 / 5 : ℝ) * saddleScale a + -(24 / 5 : ℝ) * saddleScale a) = 0 by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; norm_num; ring,
      Real.exp_zero]
  have hR : 0 ≤ Real.rpow a (1 / 4 : ℝ) := Real.rpow_nonneg ha.le _
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  calc
    _ ≤ (Real.rpow a (1 / 4 : ℝ) * ‖exp (-2 * kapaevG a a)‖) *
        ((K / a) * saddleHalfDecay a ^ 2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((K / a) * Real.rpow a (1 / 4 : ℝ)) * (‖exp (-2 * kapaevG a a)‖ * saddleHalfDecay a ^ 2) :=
      by ring
    _ = _ := by
      simp only [Real.rpow_eq_pow]
      rw [hE, mul_one, div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add ha]
      congr 2
      norm_num

/-- The two solutions of the exact five-component equations have the original Gaussian coefficient. -/
theorem exists_kapaevFiveComponentCorrection_diagonal_leading {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (σ τ : ℂ) :
    ∃ f g : ℝ → KapaevFiveComponentMatrixDensity ρ,
      (∀ᶠ a : ℝ in atTop, ∃ (h : KapaevMixedContourScale a ρ) (qw qz : ℝ≥0)
        (hw : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h σ i j) qw)
        (hz : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h τ i j) qz)
        (u v : KapaevFiveComponentMatrixDensity ρ),
        f a = kapaevFiveComponentResidualDensity h σ +
          mulKapaevFiveComponentJump u (kapaevFiveComponentResidualDensity h σ) hw ∧
        g a = kapaevFiveComponentResidualDensity h τ +
          mulKapaevFiveComponentJump v (kapaevFiveComponentResidualDensity h τ) hz ∧
        u = kapaevFiveComponentMatrixBoundary h false (f a) ∧
        v = kapaevFiveComponentMatrixBoundary h false (g a)) ∧
      Tendsto (fun a : ℝ => (Real.rpow a (1 / 4 : ℝ) : ℂ) * exp (-2 * kapaevG a a) *
        (kapaevFiveComponentCauchyCoefficient a ρ (f a 0 0) -
          kapaevFiveComponentCauchyCoefficient a ρ (g a 0 0))) atTop
        (𝓝 ((σ - τ) / (4 * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
          (Real.rpow 3 (1 / 4 : ℝ) : ℂ)))) := by
  classical
  obtain ⟨K, hK, hb⟩ := eventually_kapaevFiveComponentNonlinearCoefficient_difference_bound hρ σ τ
  let P (a : ℝ) (F : KapaevFiveComponentMatrixDensity ρ × KapaevFiveComponentMatrixDensity ρ) : Prop :=
    0 < a ∧ ∃ (h : KapaevMixedContourScale a ρ) (qw qz : ℝ≥0)
      (hw : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h σ i j) qw)
      (hz : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h τ i j) qz)
      (u v : KapaevFiveComponentMatrixDensity ρ),
      let w := kapaevFiveComponentResidualDensity h σ
      let z := kapaevFiveComponentResidualDensity h τ
      F.1 = w + mulKapaevFiveComponentJump u w hw ∧
      F.2 = z + mulKapaevFiveComponentJump v z hz ∧
      u = kapaevFiveComponentMatrixBoundary h false F.1 ∧
      v = kapaevFiveComponentMatrixBoundary h false F.2 ∧
      ‖kapaevFiveComponentCauchyCoefficient a ρ (mulKapaevFiveComponentJump u w hw 0 0) -
          kapaevFiveComponentCauchyCoefficient a ρ (mulKapaevFiveComponentJump v z hz 0 0)‖ ≤
          (K / a) * saddleHalfDecay a ^ 2
  have hP : ∀ᶠ a : ℝ in atTop, ∃ F, P a F := by
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / ρ)] with a hA ha hRad
    let h : KapaevMixedContourScale a ρ := ⟨ha, hρ, hρ₁, (div_le_iff₀ hρ).mp hRad⟩
    obtain ⟨qw, qz, hw, hz, hsw, hsz, hh⟩ := hA h
    let w := kapaevFiveComponentResidualDensity h σ
    let z := kapaevFiveComponentResidualDensity h τ
    obtain ⟨u, hu, -⟩ := existsUnique_kapaevFiveComponentMatrixCorrection h w hw hsw
    obtain ⟨v, hv, -⟩ := existsUnique_kapaevFiveComponentMatrixCorrection h z hz hsz
    refine ⟨(w + mulKapaevFiveComponentJump u w hw, z + mulKapaevFiveComponentJump v z hz),
      h.positiveScale, h, qw, qz, hw, hz, u, v, rfl, rfl, hu.1, hv.1, hh u v hu.1 hv.1 0 0⟩
  let F (a : ℝ) := if hp : ∃ F, P a F then Classical.choose hp else 0
  have hF : ∀ᶠ a : ℝ in atTop, P a (F a) := hP.mono fun a hp => by
    dsimp only [F]
    rw [dite_eq_left hp]
    exact Classical.choose_spec hp
  refine ⟨fun a => (F a).1, fun a => (F a).2, ?_, ?_⟩
  · filter_upwards [hF] with a ha
    obtain ⟨_, h, qw, qz, hw, hz, u, v, h₁, h₂, hu, hv, _⟩ := ha
    exact ⟨h, qw, qz, hw, hz, u, v, h₁, h₂, hu, hv⟩
  · let W (a : ℝ) : ℂ := (Real.rpow a (1 / 4 : ℝ) : ℂ) * exp (-2 * kapaevG a a)
    let d (a : ℝ) : ℂ := kapaevFiveComponentCauchyCoefficient a ρ ((F a).1 0 0) -
      kapaevFiveComponentCauchyCoefficient a ρ ((F a).2 0 0) - actualSaddleP1 a (σ - τ) 0 0
    have hError : Tendsto (fun a : ℝ => W a * d a) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hDecay : Tendsto (fun a : ℝ => K * Real.rpow a (-(3 / 4) : ℝ)) atTop (𝓝 0) := by
        simpa only [Real.rpow_eq_pow, mul_zero] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul K
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hDecay
      filter_upwards [hF] with a ha
      obtain ⟨ha, h, qw, qz, hw, hz, u, v, h₁, h₂, hu, hv, herr⟩ := ha
      have hCorrect : d a = kapaevFiveComponentCauchyCoefficient a ρ
          (mulKapaevFiveComponentJump u (kapaevFiveComponentResidualDensity h σ) hw 0 0) -
        kapaevFiveComponentCauchyCoefficient a ρ
          (mulKapaevFiveComponentJump v (kapaevFiveComponentResidualDensity h τ) hz 0 0) := by
        dsimp only [d]
        rw [h₁, h₂]
        simp only [Pi.add_apply, kapaevFiveComponentCauchyCoefficient_add h]
        rw [← kapaevFiveComponentResidualDensity_diagonal_coefficient_sub h σ τ]
        abel
      exact norm_weighted_saddleRemainder_le ha _ (by rw [hCorrect]; exact herr)
    have hSum := (actualSaddleP1_leading (σ - τ)).add hError
    rw [add_zero] at hSum
    refine hSum.congr' (Eventually.of_forall fun a => ?_)
    change W a * actualSaddleP1 a (σ - τ) 0 0 + W a * d a = W a * _
    dsimp only [d]
    ring

end WP.Analysis.PainleveKapaevSaddleActual
