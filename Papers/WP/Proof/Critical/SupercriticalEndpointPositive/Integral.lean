import Papers.WP.Proof.Critical.SupercriticalEndpointPositive.Allocation
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PositiveComplete

/-! Sum the original positive-genus length integrals at the endpoint scale. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseGeometry.EndpointPositive
open Set WP.Analysis WP.RandomGeometry WP.V5.CompetingCuts
open scoped BigOperators

lemma endpoint_denominator (ε : ℝ) (hε : 0 < ε) :
    Real.rpow ε (3/2 : ℝ) = ε * Real.sqrt ε := by
  simp only [Real.sqrt_eq_rpow, Real.rpow_eq_pow]
  rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hε, Real.rpow_one]

lemma moment_rank_identity (C u ε d : ℝ) (hε : 0 < ε) (hd : 0 < d) (r : ℕ) :
    (2 * Real.pi * u / (d * ε)) ^ (2*r) * C ^ r * Real.rpow ε ((r : ℝ)/2) =
      (C * (2*Real.pi/d)^2 * (u^2 / Real.rpow ε (3/2 : ℝ))) ^ r := by
  have hroot : Real.rpow ε ((r : ℝ)/2) = (Real.sqrt ε)^r := by
    simp only [Real.sqrt_eq_rpow, Real.rpow_eq_pow]
    rw [show (r : ℝ)/2 = (1/2 : ℝ)*(r : ℝ) by ring, Real.rpow_mul_natCast hε.le]
  rw [hroot,pow_mul,←mul_pow,←mul_pow,endpoint_denominator ε hε]
  congr 1
  have hS := Real.sqrt_pos.mpr hε
  field_simp [hd.ne', hε.ne', hS.ne']
  ring_nf
  rw [Real.sq_sqrt hε.le]

/-- The exact simplex/twist factor contributes `u^(2r)/(r! * epsilon^(3r/2))`
after the rank power of the original tilted allocation is included. -/
theorem positive_genus_integral_endpoint (P : PsiTheory) :
    ∃ D c d K : ℝ, 0 < D ∧ 0 < c ∧ 0 < d ∧ d ≤ 1 ∧ 1 ≤ K ∧
      ∃ g₀ : ℕ, 17 ≤ g₀ ∧ ∀ g n : ℕ, g₀ ≤ g → K * (g : ℝ) ≤ n →
      ∀ i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r → i+j+r=g+1 →
      complexity i r ≤ complexity j r →
      ∀ u ∈ Icc (0 : ℝ) (d * denseEpsilon g n),
        positiveGenusIntegralBound P g n i j r u ≤
          (D * (u^2 / Real.rpow (denseEpsilon g n) (3/2 : ℝ)))^r /
            (r.factorial : ℝ) / (g : ℝ) *
              (Real.exp (-c * (complexity i r : ℝ)) / Real.sqrt (complexity i r : ℝ)) := by
  obtain ⟨C,c,δ,K,hC,hc,hδ,hK,g₀,hg₀,halloc⟩ := positive_genus_allocation_endpoint P
  let d := min 1 (δ/(4*Real.pi))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hδ (by positivity))
  let D := C*(2*Real.pi/(δ/2))^2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,c,d,K,hD,hc,hd,min_le_left _ _,hK,g₀,hg₀,?_⟩
  intro g n hg hng i j r hi hj hr he hord u hu
  have hgR : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hgn : g ≤ n := by
    have h: (g : ℝ) ≤ n := by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hK hgR).trans hng
    exact_mod_cast h
  have hg17 : 17 ≤ g := hg₀.trans hg
  have hn2 : 2 ≤ n := by omega
  let ε := denseEpsilon g n
  let s := (δ/2)*ε
  have hsad := WP.V5.Stage1.ShortFS3.source_saddle_spec g n (by omega) hn2
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hsad.1.2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hcut : (2*Real.pi*u+s) ∈ Icc (0 : ℝ) (δ * ε) := by
    refine ⟨by positivity [hu.1],?_⟩
    have hb := hu.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le)
    have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*Real.pi by positivity)
    have hdiv : 2*Real.pi*(δ/(4*Real.pi)*ε) = (δ/2)*ε := by field_simp; ring
    rw [hdiv] at h
    dsimp [s]
    linarith
  have hp := halloc g n hg hng i j r hi hj hr he hord (2*Real.pi*u+s) hcut
  have hpow := moment_rank_identity C u ε (δ/2) hε (by positivity) r
  have hfactor : 0 ≤ (2*Real.pi*u/s)^(2*r)/(r.factorial : ℝ) := by positivity [hu.1]
  calc
    _ ≤ (2*Real.pi*u/s)^(2*r)/(r.factorial : ℝ) *
        (Real.exp ((2*Real.pi*u+s)*(complexity i r : ℝ)) *
          tiltedGenusAllocation P g n i j r (2*Real.pi*u+s)) :=
      positive_genus_integral_le_tilt P g n i j r (by omega) hr u s hu.1 hs
    _ ≤ (2*Real.pi*u/s)^(2*r)/(r.factorial : ℝ) *
          (C^r * Real.rpow ε ((r : ℝ)/2) / (g : ℝ) *
            Real.exp (-c*(complexity i r : ℝ)) / Real.sqrt (complexity i r : ℝ)) :=
      mul_le_mul_of_nonneg_left hp hfactor
    _ = _ := by
      rw [←hpow]
      dsimp only [s]
      ring

lemma endpoint_rank_parameter_le_one (u ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu : 0 ≤ u) (huε : u ≤ ε) : u^2 / Real.rpow ε (3/2 : ℝ) ≤ 1 := by
  have hx1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hq : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
  rw [endpoint_denominator ε hε]
  apply (div_le_iff₀ (mul_pos hε (Real.sqrt_pos.mpr hε))).mpr
  have hu2 := pow_le_pow_left₀ hu huε 2
  nlinarith [mul_le_mul_of_nonneg_left hq hε.le]

/-- Summation includes every positive genus pair and rank, with arbitrary
cutoff N, and retains the Q.1 endpoint factor in the final bound. -/
theorem all_positive_integrals_endpoint (P : PsiTheory) :
    ∃ C d K : ℝ, 0 < C ∧ 0 < d ∧ 1 ≤ K ∧
      ∃ g₀ : ℕ, 17 ≤ g₀ ∧ ∀ g n : ℕ, g₀ ≤ g → K * (g : ℝ) ≤ n →
      ∀ u ∈ Icc (0 : ℝ) (d * denseEpsilon g n), ∀ N : ℕ,
        allPositiveIntegralBound P g n N u ≤
          C * u^2 / ((g : ℝ) * Real.rpow (denseEpsilon g n) (3/2 : ℝ)) := by
  obtain ⟨D,c,d,K,hD,hc,hd,hd1,hK,g₀,hg₀,hbound⟩ := positive_genus_integral_endpoint P
  let E := (1 - Real.exp (-c))⁻¹
  have hE : 0 < E := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  refine ⟨E*D*Real.exp D,d,K,by positivity,hd,hK,g₀,hg₀,?_⟩
  intro g n hg hng u hu N
  have hg17 : 17 ≤ g := hg₀.trans hg
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hgn : g ≤ n := by
    have h: (g : ℝ) ≤ n := by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hK hgR.le).trans hng
    exact_mod_cast h
  have hn2 : 2 ≤ n := by omega
  let ε := denseEpsilon g n
  let B := D * (u^2 / Real.rpow ε (3/2 : ℝ))
  have hs := (WP.V5.Stage1.ShortFS3.source_saddle_spec g n (by omega) hn2).1
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hs.2)
  have hε1 : ε ≤ 1 := sub_le_self _ (div_nonneg hs.1.le xCritical_pos_parameter.le)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have huε : u ≤ ε := hu.2.trans (by nlinarith [mul_le_mul_of_nonneg_right hd1 hε.le])
  have hBD : B ≤ D := by
    have h := mul_le_mul_of_nonneg_left (endpoint_rank_parameter_le_one u ε hε hε1 hu.1 huε) hD.le
    simpa only [mul_one] using h
  have rank_bound (r : ℕ) (hr : 1 ≤ r) :
      positiveRankIntegralBound P g n r u ≤ E/(g : ℝ)*(B^r/(r.factorial : ℝ)) := by
    let F := B^r/(r.factorial : ℝ)/(g : ℝ)
    have hF : 0 ≤ F := by dsimp [F]; positivity
    have hpoint (i : ℕ) :
        (if 1 ≤ i ∧ 1 ≤ g+1-r-i ∧ i+(g+1-r-i)+r=g+1 ∧
            complexity i r ≤ complexity (g+1-r-i) r then
          positiveGenusIntegralBound P g n i (g+1-r-i) r u else 0) ≤
            F * Real.exp (-c * (i : ℝ)) := by
      split_ifs with hi
      · have hp := hbound g n hg hng i (g+1-r-i) r hi.1 hi.2.1 hr hi.2.2.1 hi.2.2.2 u hu
        have hχ : i ≤ complexity i r := by unfold complexity;omega
        have hχR : (i : ℝ) ≤ complexity i r := by exact_mod_cast hχ
        have hsq : 1 ≤ Real.sqrt (complexity i r : ℝ) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast hi.1.trans hχ)
        have hExp : Real.exp (-c * (complexity i r : ℝ)) ≤ Real.exp (-c * (i : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hχR hc.le])
        exact hp.trans (mul_le_mul_of_nonneg_left
          ((div_le_self (Real.exp_pos _).le hsq).trans hExp) hF)
      · positivity
    calc
      _ ≤ ∑ i ∈ Finset.range (g+1), F * Real.exp (-c * (i : ℝ)) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = F * ∑ i ∈ Finset.range (g+1), Real.exp (-c * (i : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ F * E := mul_le_mul_of_nonneg_left (genus_decay_sum c hc (g+1)) hF
      _ = _ := by dsimp [F]; ring
  calc
    _ ≤ ∑ t ∈ Finset.range N, (E/(g : ℝ))*(B^(t+1)/((t+1).factorial : ℝ)) :=
      Finset.sum_le_sum (fun t _ => rank_bound (t+1) (by omega))
    _ = (E/(g : ℝ)) * ∑ t ∈ Finset.range N, B^(t+1)/((t+1).factorial : ℝ) :=
      (Finset.mul_sum ..).symm
    _ ≤ (E/(g : ℝ))*(B*Real.exp D) :=
      mul_le_mul_of_nonneg_left (positive_rank_exponential_sum D B hD.le hB hBD N) (by positivity)
    _ = _ := by dsimp only [B]; ring

end WP.V5.DenseGeometry.EndpointPositive
