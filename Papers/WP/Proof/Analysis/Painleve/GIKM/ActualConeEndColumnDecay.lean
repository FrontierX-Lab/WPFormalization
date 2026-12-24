import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRecessiveAngularColumn

/-! At both relevant angular endpoints the original first column decays
exponentially in a full narrow angular neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveSpectralConeActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveSpectralActual
open PainleveInfinityActual PainleveVerticalActual PainleveLowerActual
open scoped Matrix.Norms.Elementwise Topology

set_option maxHeartbeats 1600000 in
-- The proof elaborates both original cone normalizations and the matrix transport.
/-- The original recessive column remains exponentially small across a fixed
open angle interval about each saddle end. The transport uses the exact full
spectral equation and permits points on either side of the limiting direction. -/
theorem actual_first_column_decay_near_cone_end (k : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet k) (direction : ℝ) (hD : |direction| = 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ φ : ℝ,
      |φ - direction * (2 * Real.pi / 5)| < ε →
        ‖angularBalance t * (if direction = 1 then actualEntireMatrix k x else
          actualLowerEntireMatrix k x) (spectralConeRay (t ^ 2) φ) * firstSpectralColumn‖ ≤
          C * t ^ 2 * Real.exp (-(t ^ 5) / 4) := by
  obtain ⟨K,hK,hTransport⟩ := actual_angular_spectral_transport k x
  obtain ⟨ρ,hρ,hPhase⟩ := exists_conePhase_re_negative_near_endpoint direction hD
  let δ := min (Real.pi / 10) (min (ρ / 2) ((1/16 : ℝ) / K))
  have hδ : 0 < δ := lt_min (by positivity [Real.pi_pos]) (lt_min (half_pos hρ) (by positivity))
  have hδ₁ : δ ≤ Real.pi / 10 := min_le_left _ _
  have hδ₂ : δ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ (1/16 : ℝ) / K := (min_le_right _ _).trans (min_le_right _ _)
  have hδπ : δ < Real.pi / 5 := by linarith [Real.pi_pos]
  let θ := 2 * Real.pi / 5 - δ
  have hθ : θ ∈ Icc δ (2 * Real.pi / 5 - δ) := ⟨by dsimp [θ]; linarith,le_rfl⟩
  let α := direction * θ
  have hSigns : direction = 1 ∨ direction = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hD
  have hDir : direction ^ 2 = 1 := by rcases hSigns with h|h <;> norm_num [h]
  have hα : |α| < 2 * Real.pi / 5 := by
    dsimp only [α]
    rw [abs_mul,hD,one_mul,abs_of_pos (show 0 < θ by dsimp [θ]; linarith)]
    dsimp [θ]
    linarith
  have hαNear : |α-direction*(2*Real.pi/5)| < ρ := by
    rw [show α - direction*(2*Real.pi/5) = direction*(-δ) by dsimp [α,θ]; ring,
      abs_mul,hD,one_mul,abs_neg,abs_of_pos hδ]
    linarith
  obtain ⟨A,T,hA,_,hCone⟩ := actual_spectral_closed_cone_first_precision k hx hδ hδπ
  let M := A + ‖(1 : Mat2)‖ + ‖actualKapaevH k x • sigma3‖
  let F := if direction = 1 then actualEntireMatrix k x else actualLowerEntireMatrix k x
  have hF : ∀ w : ℂ, HasDerivAt F (actualLaxA k w x * F w) w := by
    intro w
    by_cases he : direction = 1
    · exact (by simpa only [F,ite_eq_left he] using actualEntireMatrix_hasDerivAt k x w)
    · exact (by simpa only [F,ite_eq_right he] using actualLowerEntireMatrix_hasDerivAt k x w)
  refine ⟨δ,16 * ‖infinityUnit‖ * M,hδ,by positivity,?_⟩
  have hPert := (cone_parameter_tendsto x).eventually (Metric.ball_mem_nhds (0 : ℂ) hρ)
  filter_upwards [hPert,eventually_ge_atTop (max T 1)] with t he ht φ hφ
  have ht₁ : 1 ≤ t := (le_max_right T 1).trans ht
  have ht₂ : 1 ≤ t^2 := one_le_pow₀ ht₁
  have hTt : T ≤ t^2 := ((le_max_left T 1).trans ht).trans (by nlinarith)
  let z := spectralConeRay (t^2) α
  have hz : ‖z‖ = t^2 := spectralConeRay_norm (sq_nonneg t) α
  have hBounds : ‖branchGaugeInv z * F z * phaseDiagonal (-infinityTheta x z) -
      (1 - (branchRoot z)⁻¹ • (actualKapaevH k x • sigma3))‖ ≤ A * (t^2) ^ (-1 : ℝ) := by
    rcases hSigns with h|h
    · simpa only [F,ite_eq_left h,α,h,one_mul,z,actualUpperSpectralNormalization] using
        (hCone (t^2) hTt θ hθ).1
    · have hn : direction ≠ 1 := by rw [h]; norm_num
      simpa only [F,ite_eq_right hn,α,h,neg_one_mul,z,actualLowerSpectralNormalization] using
        (hCone (t^2) hTt θ hθ).2
  have hRoot : ‖branchRoot z‖ = t := by
    have h := congrArg norm (branchRoot_sq z)
    rw [norm_pow,hz] at h
    nlinarith [norm_nonneg (branchRoot z)]
  let N := branchGaugeInv z * F z * phaseDiagonal (-infinityTheta x z)
  let J := (1 : Mat2) - (branchRoot z)⁻¹ • (actualKapaevH k x • sigma3)
  have hN : ‖N‖ ≤ M := by
    calc
      ‖N‖ ≤ ‖N-J‖+‖J‖ := by simpa using norm_add_le (N-J) J
      _ ≤ A * (t^2) ^ (-1 : ℝ) + (‖(1 : Mat2)‖ +
          ‖(branchRoot z)⁻¹‖ * ‖actualKapaevH k x • sigma3‖) := by
        refine add_le_add hBounds ?_
        simpa only [J,norm_smul] using norm_sub_le (1 : Mat2)
          ((branchRoot z)⁻¹ • (actualKapaevH k x • sigma3))
      _ ≤ M := by
        rw [Real.rpow_neg (sq_nonneg t),Real.rpow_one,norm_inv,hRoot]
        have h₁ := mul_le_of_le_one_right hA.le (inv_le_one_of_one_le₀ ht₂)
        have h₂ := mul_le_of_le_one_left (norm_nonneg (actualKapaevH k x • sigma3))
          (inv_le_one_of_one_le₀ ht₁)
        dsimp [M]
        linarith
  have hPhaseZ : (infinityTheta x z).re ≤ -(t^5)/2 := by
    have hPert' : ‖x/(t : ℂ)^4‖ < ρ := by simpa only [Metric.mem_ball,dist_zero_right] using he
    have hh := cone_square_theta x (zero_lt_one.trans_le ht₁) hα
    rw [spectralConeRay_square] at hh
    rw [show z = spectralConeRay (t^2) α from rfl,hh,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    have hv := mul_le_mul_of_nonneg_left (hPhase _ _ hPert' hαNear).le (show 0 ≤ t^5 by positivity)
    linarith
  let b := direction * (φ - α)
  have hb : 0 ≤ b ∧ b ≤ 2*δ := by
    have heq : b = direction * (φ - direction * (2 * Real.pi / 5)) + δ := by
      dsimp only [b,α,θ]
      linear_combination δ * hDir
    have hAbs : |direction * (φ - direction * (2 * Real.pi / 5))| < δ := by
      simpa only [abs_mul,hD,one_mul] using hφ
    rw [heq]
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hAbs
    exact ⟨by linarith, by linarith⟩
  have hφ' : α + direction*b = φ := by
    dsimp only [b]
    linear_combination (φ-α)*hDir
  have hpoint (q : ℝ) : angularSpectralPoint t α direction q =
      spectralConeRay (t^2) (α + direction*q) := by
    unfold angularSpectralPoint spectralConeRay
    rw [Complex.ofReal_pow,mul_comm I]
  have hd := hTransport F hF firstSpectralColumn t α direction b ht₁ hD hb.1
  rw [hpoint,hpoint,hφ',mul_zero,add_zero] at hd
  refine hd.trans ?_
  have hC := norm_original_first_column_of_normalization ht₁ hz hN
  have hExp : (infinityTheta x z).re + K*t^5*b ≤ -(t^5)/4 := by
    have hδK := (le_div_iff₀ hK).mp hδ₃
    have ht₅ : 0 ≤ t^5 := by positivity
    have hB : K*b ≤ 1/8 := by nlinarith [mul_le_mul_of_nonneg_left hb.2 hK.le]
    have hC' := mul_le_mul_of_nonneg_right hB ht₅
    nlinarith
  calc
    _ ≤ ((16 * ‖infinityUnit‖ * M) * t^2 * Real.exp (infinityTheta x z).re) *
         Real.exp (K*t^5*b) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    _ = (16 * ‖infinityUnit‖ * M) * t^2 *
         Real.exp ((infinityTheta x z).re + K*t^5*b) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)

#print axioms actual_first_column_decay_near_cone_end

end WP.Analysis.PainleveSpectralConeActual
