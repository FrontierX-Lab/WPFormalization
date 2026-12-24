import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.Allocation
import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.Derivatives
import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.RankTwoTilt
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarMoment

/-! The rank-two planar branch of (Q.1). The moment uses the third
derivative of the planar generating function, retaining the extra
Euler factor that improves the endpoint power at rank two. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.EndpointPlanar
open Set WP.Analysis WP.RandomGeometry WP.V5.CompetingCuts WP.V5.DenseGeometry
open scoped BigOperators

private lemma rank_two_partial_moment_le (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1),
      (a : ℝ) * realCoeff (iteratedDeriv 2 (Phi P 0)) a * x ^ a) ≤
      x * markedF P 0 3 x := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hcoef (a : ℕ) : ((a + 1 : ℕ) : ℝ) * realCoeff (iteratedDeriv 2 (Phi P 0)) (a + 1)
      = realCoeff (iteratedDeriv 3 (Phi P 0)) a := by
    rw [WP.FixedGenus.derivative_coefficient_volume, WP.FixedGenus.derivative_coefficient_volume]
    rw [show a + 1 + 2 = a + 3 by omega, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  calc
    _ = x * ∑ a ∈ Finset.range n, realCoeff (iteratedDeriv 3 (Phi P 0)) a * x ^ a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change (((a + 1 : ℕ) : ℝ) * _) * x ^ (a + 1) = _
      rw [hcoef, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (planar_derivative_partial_sum_le P 3 (by omega) x hx n) hx.1

private lemma fourth_moment_tilt (a t s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) :
    a ^ 4 * Real.exp (t * a) ≤ (6 / s ^ 3) * a * Real.exp ((t + s) * a) := by
  have h := Real.pow_div_factorial_le_exp (s * a) (mul_nonneg hs.le ha) 3
  have h' : (s * a) ^ 3 ≤ 6 * Real.exp (s * a) := by
    norm_num at h
    linarith
  have h'' : a ^ 3 ≤ (6 / s ^ 3) * Real.exp (s * a) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < s ^ 3)).mpr
    rw [mul_comm, ← mul_pow]
    exact h'
  calc
    _ = (a ^ 3) * (a * Real.exp (t * a)) := by ring
    _ ≤ (6 / s ^ 3 * Real.exp (s * a)) * (a * Real.exp (t * a)) :=
      mul_le_mul_of_nonneg_right h'' (by positivity)
    _ = _ := by rw [add_mul, Real.exp_add]; ring

private lemma rank_two_integral_le_moment (P : PsiTheory) (g n : ℕ) (hg : 2 ≤ g)
    (B e x u s : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hs : 0 < s)
    (hz : x * Real.exp (2 * Real.pi * u + s) < xCritical)
    (hAlloc : ∀ a : ℕ, a ≤ n → 1 ≤ a →
      (n.choose a : ℝ) * volumeModel P 0 (a + 2) * volumeModel P (g - 1) (n - a + 2) /
          volumeModel P g n ≤
        B * Real.sqrt e * realCoeff (iteratedDeriv 2 (Phi P 0)) a * x ^ a) :
    planarIntegralBound P g n 2 u ≤
      (B * Real.sqrt e * (2 * Real.pi * u) ^ 4 * (6 / s ^ 3)) *
        ((x * Real.exp (2 * Real.pi * u + s)) *
          markedF P 0 3 (x * Real.exp (2 * Real.pi * u + s))) := by
  let t := 2 * Real.pi * u
  let z := x * Real.exp (t + s)
  let E := B * Real.sqrt e * t ^ 4 * (6 / s ^ 3)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hz₀ : 0 ≤ z := mul_nonneg hx (Real.exp_pos _).le
  unfold planarIntegralBound
  calc
    _ ≤ ∑ a ∈ Finset.range (n + 1),
        E * ((a : ℝ) * realCoeff (iteratedDeriv 2 (Phi P 0)) a * z ^ a) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hcoeffNN : 0 ≤ realCoeff (iteratedDeriv 2 (Phi P 0)) a := by
        rw [WP.FixedGenus.derivative_coefficient_volume]
        exact div_nonneg (volumeModel_nonneg_nonempty P 0 (a + 2) (by omega)) (by positivity)
      split_ifs with hstable
      · have h := hAlloc a ha' (by omega)
        have hA : 0 ≤ B * Real.sqrt e * realCoeff (iteratedDeriv 2 (Phi P 0)) a * x ^ a :=
          by positivity
        rw [show g - 2 + 1 = g - 1 by omega, show a + 2 - 2 = a by omega]
        change _ * Real.exp (t * a) * (t * a) ^ 4 / _ ≤ _
        calc
          _ ≤ (B * Real.sqrt e * realCoeff (iteratedDeriv 2 (Phi P 0)) a * x ^ a) *
                (Real.exp (t * a) * (t * a) ^ 4) := by
            apply (div_le_self (by
              have hnum : 0 ≤ (n.choose a : ℝ) * volumeModel P 0 (a + 2) *
                volumeModel P (g - 1) (n - a + 2) / volumeModel P g n := by
                have hnpos : 0 < n := by omega
                exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                  (volumeModel_nonneg_nonempty P 0 _ (by omega)))
                  (volumeModel_nonneg_nonempty P _ _ (by omega)))
                  (volumeModel_nonneg_nonempty P _ _ hnpos)
              positivity) (by norm_num)).trans
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right h (show 0 ≤ Real.exp (t * a) * (t * a) ^ 4 by positivity)
          _ ≤ (B * Real.sqrt e * realCoeff (iteratedDeriv 2 (Phi P 0)) a * x ^ a) *
                (t ^ 4 * ((6 / s ^ 3) * (a : ℝ) * Real.exp ((t + s) * a))) := by
            apply mul_le_mul_of_nonneg_left _ hA
            rw [mul_pow, mul_left_comm]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [mul_comm]
            exact fourth_moment_tilt _ _ _ (Nat.cast_nonneg a) hs
          _ = _ := by
            dsimp [E, z]
            rw [mul_pow x, ← Real.exp_nat_mul, mul_comm (t + s) (a : ℝ)]
            ring
      · positivity
    _ = E * (∑ a ∈ Finset.range (n + 1),
        (a : ℝ) * realCoeff (iteratedDeriv 2 (Phi P 0)) a * z ^ a) :=
      (Finset.mul_sum ..).symm
    _ ≤ E * (z * markedF P 0 3 z) :=
      mul_le_mul_of_nonneg_left (rank_two_partial_moment_le P z ⟨hz₀,hz⟩ n) hE

theorem planar_rank_two_integral_endpoint (P : PsiTheory) :
    ∃ C K c : ℝ, 0 < C ∧ 2 ≤ K ∧ 0 < c ∧ ∃ g₀ : ℕ, 4 ≤ g₀ ∧
      ∀ g n : ℕ, g₀ ≤ g → K * (g : ℝ) ≤ n →
      ∀ u ∈ Icc (0 : ℝ) (c * denseEpsilon g n),
      planarIntegralBound P g n 2 u ≤ C * u ^ 4 / (denseEpsilon g n) ^ 3 := by
  obtain ⟨A, K₀, hA, hK₀, g₀, hg₀, halloc⟩ := planar_allocation_endpoint_uniform P
  obtain ⟨K₁, _, hshift⟩ := planar_saddle_deficit_uniform
  obtain ⟨K₂, _, heps⟩ := dense_epsilon_uniform
  obtain ⟨D, x₀, hD, hx₀, hx₀c, hderiv⟩ := marked_third_endpoint P
  obtain ⟨K₃, hK₃, habove⟩ := GenusBridge.saddle_above x₀ hx₀ hx₀c
  let K := max K₀ (max K₁ (max K₂ K₃))
  let B := 3 / (2 * Real.pi ^ 2) * A
  let C := B * (2 * Real.pi) ^ 4 * (6 * 256 ^ 3) * xCritical * (8 * D)
  let c := 1 / (512 * Real.pi)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity [xCritical_pos_parameter]
  refine ⟨C, K, c, hC, hK₀.trans (le_max_left _ _), by dsimp [c]; positivity, g₀, hg₀, ?_⟩
  intro g n hg hng u hu
  have hgd : 4 ≤ g := hg₀.trans hg
  have hK (a : ℝ) (ha : a ≤ K) : a * (g : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg g)).trans hng
  have hkn₀ := hK K₀ (le_max_left _ _)
  have hkn₁ := hK K₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hkn₂ := hK K₂ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hkn₃ := hK K₃ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨_, _, hε, hε1, _, _⟩ := heps g n (by omega) hkn₂
  obtain ⟨_, hlow, _⟩ := hshift g n 1 hgd hkn₁ (by omega)
  let x := primitiveSaddleX (g - 1) (n + 2)
  let e := denseEpsilon g n
  let s : ℝ := e / 256
  let t := 2 * Real.pi * u
  let z := x * Real.exp (t + s)
  have hs : 0 < s := by dsimp [s, e]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity [hu.1]
  have htu : t ≤ e / 256 := by
    dsimp [c] at hu
    have hmul := mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ 2 * Real.pi by positivity)
    convert hmul using 1
    field_simp [Real.pi_ne_zero]
    ring
  have hshiftedK : K₃ * ((g - 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    have hgsub : ((g - 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.sub_le g 1
    calc
      _ ≤ K₃ * (g : ℝ) := mul_le_mul_of_nonneg_left hgsub hK₃.le
      _ ≤ n := hkn₃
      _ ≤ _ := by norm_num
  obtain ⟨_, hx⟩ := habove (g - 1) (n + 2) (by omega) hshiftedK
  change x ∈ Ioo x₀ xCritical at hx
  have hxpos : 0 < x := hx₀.trans hx.1
  have hlow' : e / 32 ≤ 1 - x / xCritical := by
    simpa only [e, x, denseEpsilon, Nat.reduceMul] using hlow
  have hv : t+s ∈ Icc (0:ℝ) ((1 - x / xCritical) / 2) := by
    exact ⟨by positivity, by dsimp only [s]; linarith⟩
  have hzdef : e / 64 ≤ 1 - z / xCritical := by
    have := tilted_deficit_lower x (t + s) ⟨hxpos, hx.2⟩ hv
    linarith
  have hzupper : z < xCritical := (div_lt_one xCritical_pos_parameter).mp (by linarith [hε])
  have hzlower : x₀ < z := hx.1.trans_le (le_mul_of_one_le_right hxpos.le
    (Real.one_le_exp (by positivity)))
  have hsqrt : Real.sqrt e / 8 ≤ Real.sqrt (1 - z / xCritical) := by
    have h := Real.sqrt_le_sqrt hzdef
    rw [Real.sqrt_div hε.le, show Real.sqrt 64 = 8 by norm_num] at h
    exact h
  have hD' : markedF P 0 3 z ≤ (8 * D) / Real.sqrt e := by
    refine (hderiv z ⟨hzlower, hzupper⟩).trans ?_
    rw [show (8 * D) / Real.sqrt e = D / (Real.sqrt e / 8) by ring]
    exact div_le_div_of_nonneg_left hD.le (by positivity) hsqrt
  have hD'' : z * markedF P 0 3 z ≤ xCritical * ((8 * D) / Real.sqrt e) := by
    have hzpos := hx₀.trans hzlower
    exact (mul_le_mul_of_nonneg_left hD' hzpos.le).trans
      (mul_le_mul_of_nonneg_right hzupper.le (by positivity))
  obtain ⟨_, ha⟩ := halloc g n 2 hg hkn₀ (by omega) (by omega)
  have hAlloc (a : ℕ) (han : a ≤ n) (hapos : 1 ≤ a) :
      (n.choose a : ℝ) * volumeModel P 0 (a + 2) * volumeModel P (g - 1) (n - a + 2) /
          volumeModel P g n ≤
        B * Real.sqrt e * realCoeff (iteratedDeriv 2 (Phi P 0)) a * x ^ a := by
    have h := ha a han (by omega)
    simpa only [B, e, x, Nat.reduceMul, Nat.reduceSub, show g - 2 + 1 = g - 1 by omega,
      show a + 2 - 2 = a by omega, show n + 4 - 2 = n + 2 by omega,
      pow_zero, pow_one, div_one, mul_assoc] using h
  calc
    _ ≤ (B * Real.sqrt e * t ^ 4 * (6 / s ^ 3)) * (z * markedF P 0 3 z) :=
      rank_two_integral_le_moment P g n (by omega) B e x u s hB.le hε.le hxpos.le
        hu.1 hs hzupper hAlloc
    _ ≤ (B * Real.sqrt e * t ^ 4 * (6 / s ^ 3)) * (xCritical * ((8 * D) / Real.sqrt e)) :=
      mul_le_mul_of_nonneg_left hD'' (by positivity)
    _ = C * u ^ 4 / e ^ 3 := by
      dsimp [C, t, s]
      have he₀ : e ≠ 0 := hε.ne'
      have hs₀ : Real.sqrt e ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      field_simp [he₀, hs₀] <;> ring

end WP.V5.EndpointPlanar
