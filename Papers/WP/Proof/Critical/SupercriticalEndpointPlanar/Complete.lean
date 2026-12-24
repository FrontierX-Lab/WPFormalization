import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.HigherRank
import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.RankTwo
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarComplete

/-! The full small-rank planar contribution in the dense endpoint. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.EndpointPlanar
open Set WP.V5.DenseGeometry WP.V5.CompetingCuts
open scoped BigOperators

/-- Q.1's complete planar contribution for every `2 ≤ r ≤ g/2`, summing the
original cutoff integrals and all cusp allocations with one uniform bound. -/
theorem all_small_planar_endpoint_integrals_uniform (P : PsiTheory) :
    ∃ C K d : ℝ, 0<C ∧ 2≤K ∧ 0<d ∧ ∃ g₀ : ℕ, 4≤g₀ ∧
      ∀ g n : ℕ, g₀≤g → K*(g:ℝ)≤n → ∀ u∈Icc (0:ℝ) (d*denseEpsilon g n),
        allSmallPlanarIntegralBound P g n u ≤ C*u^4/(denseEpsilon g n)^3 := by
  obtain ⟨C₂,K₂,c₂,hC₂,hK₂,hc₂,G₂,hG₂,hTwo⟩ := planar_rank_two_integral_endpoint P
  obtain ⟨C₃,B,K₃,c₃,hC₃,hB,hK₃,hc₃,G₃,hG₃,hHigher⟩ := planar_higher_rank_integral_uniform P
  obtain ⟨K₄,hK₄,hscale⟩ := dense_epsilon_uniform
  let K := max (max K₂ K₃) K₄
  let d : ℝ := min (min c₂ c₃) (1/(2*(B+1)))
  let A : ℝ := max C₂ (2*C₃)
  have hA : 0 < A := hC₂.trans_le (le_max_left _ _)
  have hd : 0 < d := lt_min (lt_min hc₂ hc₃) (by positivity)
  refine ⟨2*A,K,d,by positivity,hK₄.trans (le_max_right _ _),hd,max G₂ G₃,
    hG₂.trans (le_max_left _ _),?_⟩
  intro g n hg hn u hu
  let e := denseEpsilon g n
  let q := u^2/((n:ℝ)*e^2*Real.sqrt e)
  let F := u^4/e^3
  have hK₂K : K₂≤K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₃K : K₃≤K := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨hn2,_,he,he1,hen,_⟩ := hscale g n (by omega)
    ((mul_le_mul_of_nonneg_right (le_max_right (max K₂ K₃) K₄) (Nat.cast_nonneg _)).trans hn)
  change 0<e at he
  change e≤1 at he1
  change (g:ℝ)≤e*(n:ℝ) at hen
  have hF : 0≤F := by dsimp [F]; positivity
  have hq : 0≤q := by dsimp [q]; positivity
  have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hgR : (1:ℝ) ≤ g := by exact_mod_cast (show 1≤g by omega)
  have hsqrt : e ≤ Real.sqrt e := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he1)])
  have hNsqrt : 1 ≤ (n:ℝ)*Real.sqrt e := by
    have h := mul_le_mul_of_nonneg_left hsqrt hnp.le
    nlinarith only [h,hen,hgR]
  have hdBound : d ≤ 1/(2*(B+1)) := min_le_right _ _
  have hdB : d*(2*(B+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hdBound
  have hd1 : d ≤ 1 := by nlinarith [mul_nonneg hd.le hB.le]
  have hqBound : q ≤ d^2 := by
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)*e^2*Real.sqrt e)).mpr
    have hD : d^2*e^2 ≤ d^2*((n:ℝ)*e^2*Real.sqrt e) := by
      have hm := mul_le_mul_of_nonneg_right hNsqrt (by positivity : 0≤d^2*e^2)
      nlinarith only [hm]
    have hu2 := pow_le_pow_left₀ hu.1 (show u≤d*e from hu.2) 2
    rw [mul_pow] at hu2
    exact hu2.trans hD
  have hqD : q ≤ d := hqBound.trans (by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)])
  have hq1 : q ≤ 1 := hqD.trans hd1
  have hhalf : B*q ≤ 1/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hqD hB.le,hdB,hd.le]
  have hWindow₂ : u∈Icc (0:ℝ) (c₂*denseEpsilon g n) :=
    ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_right
      ((min_le_left (min c₂ c₃) _).trans (min_le_left c₂ c₃)) he.le)⟩
  have hWindow₃ : u∈Icc (0:ℝ) (c₃*denseEpsilon g n) :=
    ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_right
      ((min_le_left (min c₂ c₃) _).trans (min_le_right c₂ c₃)) he.le)⟩
  have hrank (r : ℕ) (hr : 2≤r) (hrg : 2*r≤g) :
      planarIntegralBound P g n r u ≤ (4*A*F)*(1/2:ℝ)^r := by
    rcases eq_or_lt_of_le hr with h | h
    · subst r
      have ht := hTwo g n ((le_max_left _ _).trans hg)
        ((mul_le_mul_of_nonneg_right hK₂K (Nat.cast_nonneg _)).trans hn) u hWindow₂
      calc
        _ ≤ C₂*F := by dsimp only [F,e]; simpa only [mul_div_assoc] using ht
        _ ≤ A*F := mul_le_mul_of_nonneg_right (le_max_left _ _) hF
        _ = _ := by ring
    · have hr₃ : r=(r-3)+3 := by omega
      have hh := hHigher g n (r-3) ((le_max_right _ _).trans hg)
        ((mul_le_mul_of_nonneg_right hK₃K (Nat.cast_nonneg _)).trans hn) (by omega) u hWindow₃
      dsimp only at hh
      rw [← hr₃] at hh
      calc
        _ ≤ C₃*F*q*(B*q)^(r-3) := hh
        _ ≤ C₃*F*(1/2:ℝ)^(r-3) := by
          exact (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (by positivity : 0≤C₃*F) hq1) (pow_nonneg (by positivity) _)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf _) (by positivity))
        _ = (2*C₃)*F*(1/2:ℝ)^(r-2) := by
          rw [show r-2=(r-3)+1 by omega,pow_succ]
          ring
        _ ≤ A*F*(1/2:ℝ)^(r-2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hF) (by positivity)
        _ = _ := by
          have hp : (1/2:ℝ)^r = (1/2:ℝ)^(r-2)*(1/2:ℝ)^2 := by
            rw [← pow_add,show r-2+2=r by omega]
          rw [hp]
          ring
  calc
    _ ≤ ∑ r ∈ Finset.range (g+1), if 2≤r then (4*A*F)*(1/2:ℝ)^r else 0 := by
      unfold allSmallPlanarIntegralBound
      apply Finset.sum_le_sum
      intro r _
      by_cases hr : 2≤r
      · rw [ite_eq_left hr]
        by_cases hrg : 2*r≤g
        · rw [ite_eq_left ⟨hr,hrg⟩]
          exact hrank r hr hrg
        · rw [ite_eq_right (by omega)]
          positivity
      · rw [ite_eq_right hr,ite_eq_right (by omega)]
    _ ≤ 2*(4*A*F)*(1/2:ℝ)^2 := by
      have h := geometric_from_two (1/2) (4*A*F) (by norm_num) (le_refl _) (by positivity) (g-1)
      simpa only [show g-1+2=g+1 by omega] using h
    _ = _ := by dsimp [F,e];ring

end WP.V5.EndpointPlanar
