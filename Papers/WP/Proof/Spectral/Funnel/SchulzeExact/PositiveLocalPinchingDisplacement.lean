import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderSameSideRadialDerivative
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderAcrossWaistAreaDisplacement

/-! At each positive waist the actual compact transition and complete
signed output model admit a uniform local relative displacement bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.SchulzeExact

private theorem sqrt_two_squares_le_sum (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x^2+y^2) ≤ x+y := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hx hy)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith only [mul_nonneg hx hy]

private theorem cosh_quadratic_lower (d : ℝ) : 1+d^2/2 ≤ Real.cosh d := by
  have hS : (d/2)^2 ≤ Real.sinh (d/2)^2 := by
    by_cases h : 0 ≤ d/2
    · exact (sq_le_sq₀ h (Real.sinh_nonneg_iff.mpr h)).mpr (Real.self_le_sinh_iff.mpr h)
    · have hn : 0 ≤ -(d/2) := neg_nonneg.mpr (le_of_not_ge h)
      simpa only [Real.sinh_neg,neg_sq] using
        (sq_le_sq₀ hn (Real.sinh_nonneg_iff.mpr hn)).mpr (Real.self_le_sinh_iff.mpr hn)
  have h := Real.cosh_two_mul (d/2)
  rw [show 2*(d/2)=d by ring] at h
  nlinarith only [h,hS,Real.cosh_sq_sub_sinh_sq (d/2)]

/-- A local positive waist window requires only ordinary separation of
the two physical supports. The inequality is uniform to the far end. -/
theorem positive_local_pinching_displacement (δ L A A₁ B : ℝ)
    (hδ : 0 < δ) (hδL : δ ≤ L) (hA : 0 < A) (hAA : A ≤ A₁)
    (hB : 0 ≤ B) (hBA : B < A) :
    ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ell a b ξ : ℝ,
      δ ≤ ell → ell ≤ L → A ≤ a → a ≤ A₁ → b ≤ B →
      let σ (x : ℝ) := if 0 < b then sameSideCylinderDisplacement ell x b ξ
        else acrossWaistAreaDisplacement ell x (-b) ξ
      c*(1+|b|)*(1+ξ^2) ≤ σ a ∧ ‖deriv σ a‖ ≤ C*σ a := by
  let d := A-B
  let D := (L+A₁)*(L+B)+A₁*B+L^2
  let cS := min (2*d^2/D) (δ^2)/(1+B)
  let k := min δ 1 / 2
  let m := A^2/(2*L+A₁)
  let cA := k*(min (2*m/L^2) δ)
  let c := min cS cA
  let C := max (2/d+1/A) ((1+2/cA)/A)
  have hd : 0 < d := sub_pos.mpr hBA
  have hL := hδ.trans_le hδL
  have hA₁ := hA.trans_le hAA
  have hD : 0 < D := by dsimp only [D]; positivity
  have hcS : 0 < cS := div_pos (lt_min (by positivity) (by positivity)) (by positivity)
  have hk : 0 < k := half_pos (lt_min hδ zero_lt_one)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hcA : 0 < cA := mul_pos hk (lt_min (by positivity) hδ)
  refine ⟨c,lt_min hcS hcA,C,(by dsimp only [C]; positivity),?_⟩
  intro ell a b ξ he heL ha ha₁ hb
  let q := Real.sqrt (ell^2+b^2)
  let p := Real.sqrt (ell^2+a^2)
  have he₀ := hδ.trans_le he
  have ha₀ := hA.trans_le ha
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hpe : ell ≤ p := (Real.le_sqrt he₀.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg a))
  have hqe : ell ≤ q := (Real.le_sqrt he₀.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg b))
  have hpL : p ≤ L+A₁ := (sqrt_two_squares_le_sum ell a he₀.le ha₀.le).trans (add_le_add heL ha₁)
  have hpd := he.trans hpe
  have hqd := he.trans hqe
  dsimp only
  by_cases hb₀ : 0 < b
  · simp only [ite_eq_left hb₀,abs_of_pos hb₀]
    let D₀ := p*q+a*b+ell^2
    let σ := sameSideCylinderDisplacement ell a b ξ
    have hD₀ : 0 < D₀ := by dsimp only [D₀]; positivity
    have hqL : q ≤ L+B := (sqrt_two_squares_le_sum ell b he₀.le hb₀.le).trans (add_le_add heL hb)
    have hDle : D₀ ≤ D := by
      apply add_le_add (add_le_add (mul_le_mul hpL hqL hq.le (by positivity))
        (mul_le_mul ha₁ hb hb₀.le hA₁.le))
      exact pow_le_pow_left₀ he₀.le heL _
    have hgap : d ≤ a-b := by dsimp only [d]; linarith only [ha,hb]
    have hRad : 2*d^2/D ≤ 2*(a-b)^2/D₀ := calc
      _ ≤ 2*d^2/D₀ := div_le_div_of_nonneg_left (by positivity) hD₀ hDle
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd.le hgap _) (by norm_num)) hD₀.le
    have hAng : δ^2*ξ^2 ≤ 4*(p*q)*cylinderAngularSlope ell ξ^2 := by
      calc
        _ = (δ*δ)*ξ^2 := by rw [pow_two δ]
        _ ≤ p*q*ξ^2 := mul_le_mul_of_nonneg_right
          (mul_le_mul hpd hqd hδ.le hp.le) (sq_nonneg ξ)
        _ = 4*(p*q)*(ξ/2)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (cylinderAngularSlope_square_lower ell ξ he₀.le) (by positivity)
    have hM : min (2*d^2/D) (δ^2) * (1+ξ^2) ≤ σ := by
      change _ ≤ 2*(a-b)^2/D₀+4*(p*q)*cylinderAngularSlope ell ξ^2
      rw [mul_add,mul_one]
      exact add_le_add ((min_le_left _ _).trans hRad)
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ξ)).trans hAng)
    have hcB : c*(1+b) ≤ min (2*d^2/D) (δ^2) := calc
      _ ≤ cS*(1+B) := mul_le_mul (min_le_left _ _) (by linarith) (by positivity) hcS.le
      _ = _ := by dsimp only [cS]; field_simp [show 1+B ≠ 0 by positivity]
    refine ⟨(mul_le_mul_of_nonneg_right hcB (by positivity)).trans hM,?_⟩
    have hDeriv := same_side_radial_derivative_gap_bound A d a b ell ξ hA hd ha hb₀
      (hgap.trans (le_abs_self _))
    have hσ : 0 ≤ σ := (by dsimp only [σ,sameSideCylinderDisplacement]; positivity)
    exact hDeriv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ)
  · simp only [ite_eq_right hb₀,abs_of_nonpos (le_of_not_gt hb₀)]
    let u := -b
    let σ := acrossWaistAreaDisplacement ell a u ξ
    have hu : 0 ≤ u := neg_nonneg.mpr (le_of_not_gt hb₀)
    have hqu : u ≤ q := (Real.le_sqrt hu (by positivity)).mpr
      (by simpa only [u,neg_sq] using
        (show b^2 ≤ ell^2+b^2 from le_add_of_nonneg_left (sq_nonneg ell)))
    have hqg : k*(1+u) ≤ q := by
      have hk₂ : 2*k = min δ 1 := by dsimp only [k]; ring
      have hkδ : 2*k ≤ δ := hk₂.trans_le (min_le_left _ _)
      have hk₁ : 2*k ≤ 1 := hk₂.trans_le (min_le_right _ _)
      have h₁ : 2*k*1 ≤ q := by simpa only [mul_one] using hkδ.trans hqd
      have h₂ := (mul_le_mul_of_nonneg_right hk₁ hu).trans (by simpa only [one_mul] using hqu)
      linarith only [h₁,h₂,show 2*(k*(1+u)) = (2*k)*1+(2*k)*u by ring]
    have hpDiff : m ≤ p-ell := by
      have hs : p^2 = ell^2+a^2 := Real.sq_sqrt (by positivity)
      have hsum : 0 < p+ell := add_pos hp he₀
      have hnum : A^2 ≤ a^2 := pow_le_pow_left₀ hA.le ha _
      calc
        _ ≤ a^2/(2*L+A₁) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ a^2/(p+ell) := div_le_div_of_nonneg_left (by positivity) hsum (by linarith only [hpL,heL])
        _ = _ := by apply (div_eq_iff hsum.ne').mpr; nlinarith only [hs]
    have hRad : (2*m/L^2)*q ≤ 2*(p*q+a*u-ell^2)/ell^2 := by
      have hRest : (p-ell)*q ≤ p*q+a*u-ell^2 := by
        have hMul := mul_le_mul_of_nonneg_left hqe he₀.le
        nlinarith only [hMul,mul_nonneg ha₀.le hu]
      have hNum : 2*m*q ≤ 2*(p*q+a*u-ell^2) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hpDiff hq.le).trans hRest) (by norm_num : (0 : ℝ) ≤ 2)
      calc
        _ = (2*m*q)/L^2 := by ring
        _ ≤ (2*m*q)/ell^2 := div_le_div_of_nonneg_left (by positivity)
          (sq_pos_of_pos he₀) (pow_le_pow_left₀ he₀.le heL _)
        _ ≤ _ := div_le_div_of_nonneg_right hNum (sq_nonneg ell)
    have hAng : δ*q*ξ^2 ≤ 2*p*q*(Real.cosh (ell*ξ)-1)/ell^2 := by
      have hCos := cosh_quadratic_lower (ell*ξ)
      have hC : ell^2*ξ^2 ≤ 2*(Real.cosh (ell*ξ)-1) := by
        rw [← mul_pow]
        linarith only [hCos]
      calc
        _ ≤ p*q*ξ^2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpd hq.le) (sq_nonneg ξ)
        _ = (p*q*(ell^2*ξ^2))/ell^2 := by field_simp [he₀.ne'] <;> ring
        _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity))
          (sq_nonneg ell)).trans_eq (by ring)
    have hM : cA*(1+u)*(1+ξ^2) ≤ σ := by
      have hMin : min (2*m/L^2) δ * q * (1+ξ^2) ≤ σ := by
        rw [mul_add,mul_one]
        have hL₁ := (mul_le_mul_of_nonneg_right (min_le_left (2*m/L^2) δ) hq.le).trans hRad
        have hL₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (min_le_right (2*m/L^2) δ) hq.le) (sq_nonneg ξ)).trans hAng
        have h := add_le_add hL₁ hL₂
        refine h.trans_eq ?_
        unfold σ acrossWaistAreaDisplacement
        simp only [u,neg_sq]
        change _ = 2*((p*q*Real.cosh (ell*ξ)+a*u)/ell^2-1)
        field_simp [he₀.ne']
        ring
      apply le_trans ?_ hMin
      rw [show cA*(1+u) = (min (2*m/L^2) δ)*(k*(1+u)) by dsimp only [cA]; ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hqg (le_min (by positivity) hδ.le)) (by positivity)
    have hσ : cA ≤ σ := by
      have hu₁ : 1 ≤ 1+u := le_add_of_nonneg_right hu
      have hξ₁ : 1 ≤ 1+ξ^2 := le_add_of_nonneg_right (sq_nonneg ξ)
      have hCu : 0 ≤ cA*(1+u) := mul_nonneg hcA.le (zero_le_one.trans hu₁)
      exact (le_mul_of_one_le_right hcA.le hu₁).trans ((le_mul_of_one_le_right hCu hξ₁).trans hM)
    refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (min_le_right cS cA) (by positivity)) (by positivity)).trans hM,?_⟩
    have hD' := across_waist_area_radial_derivative_add_bound ell a u ξ he₀ ha₀ hu
    have hBound : ‖deriv (fun x => acrossWaistAreaDisplacement ell x u ξ) a‖ ≤ (σ+2)/A := by
      apply (le_div_iff₀ hA).mpr
      rw [mul_comm _ A]
      exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hD'
    calc
      _ ≤ (σ+2)/A := hBound
      _ ≤ ((1+2/cA)/A)*σ := by
        have h₂ : 2 ≤ (2/cA)*σ := calc
          _ = (2/cA)*cA := by field_simp [hcA.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hσ (by positivity)
        rw [show ((1+2/cA)/A)*σ = (σ+(2/cA)*σ)/A by ring]
        exact div_le_div_of_nonneg_right (add_le_add le_rfl h₂) hA.le
      _ ≤ C*σ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hcA.le.trans hσ)

end WP.V5.Spectral.SchulzeExact
