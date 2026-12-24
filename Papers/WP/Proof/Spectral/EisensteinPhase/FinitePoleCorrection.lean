import Papers.WP.Proof.Spectral.EisensteinPhase.RealPoleFactors

/-! Remove the finite actual real pole divisor by the corresponding
finite product of reflected factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Filter
open scoped Topology BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

def criticalBoundaryPoint (r : ℝ) : ℂ := (1/2:ℂ)+(r:ℂ)*Complex.I

theorem criticalBoundaryPoint_re (r : ℝ) : (criticalBoundaryPoint r).re=1/2 := by
  norm_num [criticalBoundaryPoint,Complex.add_re,Complex.mul_re]

theorem eq_criticalBoundaryPoint_of_re {z : ℂ} (hz : Complex.re z=1/2) :
    z=criticalBoundaryPoint z.im := by
  apply Complex.ext
  · rw [criticalBoundaryPoint_re,hz]
  · norm_num [criticalBoundaryPoint,Complex.add_im,Complex.mul_im]

def realPoleProduct {M : ℕ} (p : Fin M→ℝ) (z : ℂ) : ℂ :=
  ∏ j, realPoleFactor (p j) z

variable {M : ℕ} (p : Fin M→ℝ) (hp : ∀ j, (1/2:ℝ)<p j)

include hp

theorem realPoleProduct_analyticAt {z : ℂ} (hz : (1/2:ℝ)≤Complex.re z) :
    AnalyticAt ℂ (realPoleProduct p) z :=
  Finset.analyticAt_fun_prod Finset.univ fun j _ => realPoleFactor_analyticAt (hp j) hz

theorem realPoleProduct_norm_le_one {z : ℂ} (hz : (1/2:ℝ)≤Complex.re z) :
    ‖realPoleProduct p z‖≤1 := by
  unfold realPoleProduct
  rw [norm_prod]
  simpa only [Finset.prod_const_one] using
    Finset.prod_le_prod₀ (fun j _ => norm_nonneg (realPoleFactor (p j) z))
      (fun j _ => realPoleFactor_norm_le_one (hp j) hz)

theorem realPoleProduct_norm_boundary (r : ℝ) : ‖realPoleProduct p (criticalBoundaryPoint r)‖=1 := by
  simp only [realPoleProduct,norm_prod,criticalBoundaryPoint,
    realPoleFactor_norm_boundary (hp _),Finset.prod_const_one]

theorem realPoleProduct_order {z : ℂ} (hz : (1/2:ℝ)≤Complex.re z) :
    meromorphicOrderAt (realPoleProduct p) z = (((Finset.univ.filter fun j => (p j:ℂ)=z).card : ℤ):WithTop ℤ) := by
  classical
  change meromorphicOrderAt (fun w => ∏ j, realPoleFactor (p j) w) z = _
  rw [meromorphicOrderAt_fun_prod (fun j _ => (realPoleFactor_analyticAt (hp j) hz).meromorphicAt)]
  simp only [realPoleFactor_order (hp _) hz, ←Finset.sum_filter, Finset.sum_const,nsmul_one]
  norm_cast

theorem real_logDeriv_realPoleProduct_boundary (r : ℝ) :
    (logDeriv (realPoleProduct p) (criticalBoundaryPoint r)).re =
      -(∑ j, 2*(p j-1/2)/((p j-1/2)^2+r^2)) := by
  let z := criticalBoundaryPoint r
  have hz : (1/2:ℝ)≤Complex.re z := (criticalBoundaryPoint_re r).ge
  have hB (j : Fin M) : realPoleFactor (p j) z ≠ 0 :=
    norm_ne_zero_iff.mp (by
      unfold z criticalBoundaryPoint
      rw [realPoleFactor_norm_boundary (hp j) r]
      exact one_ne_zero)
  have hd (j : Fin M) : DifferentiableAt ℂ (realPoleFactor (p j)) z :=
    (realPoleFactor_analyticAt (hp j) hz).differentiableAt
  have hEq : realPoleProduct p = ∏ j ∈ Finset.univ, realPoleFactor (p j) := by
    funext z'
    simp [realPoleProduct,Finset.prod_apply]
  rw [hEq,logDeriv_prod (fun j _ => hB j) (fun j _ => hd j),
    ←Complex.reCLM_apply,map_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact real_logDeriv_realPoleFactor_boundary (hp j) r

/-- The normal holomorphic representative has the original corrected
values near every point where the original determinant is analytic. -/
theorem exists_analytic_real_pole_correction (φ : ℂ→ℂ)
    (hMer : ∀ z : ℂ, (1/2:ℝ)<Complex.re z → MeromorphicAt φ z)
    (hNeg : ∀ z : ℂ, (1/2:ℝ)<Complex.re z → meromorphicOrderAt φ z < 0 →
      meromorphicOrderAt φ z = ((-((Finset.univ.filter fun j => (p j:ℂ)=z).card : ℤ)):WithTop ℤ))
    (hCritical : ∀ r, AnalyticAt ℂ φ (criticalBoundaryPoint r)) :
    ∃ F : ℂ→ℂ,
      (∀ z : ℂ, (1/2:ℝ)≤Complex.re z → AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, (1/2:ℝ)≤Complex.re z → AnalyticAt ℂ φ z →
        F =ᶠ[𝓝 z] (fun w => realPoleProduct p w*φ w) := by
  let U : Set ℂ := {z | (1/2:ℝ)≤Complex.re z}
  let ψ : ℂ→ℂ := fun z => realPoleProduct p z*φ z
  have hM : MeromorphicOn ψ U := by
    intro z hz
    have hB := realPoleProduct_analyticAt p hp hz
    apply hB.meromorphicAt.mul
    rcases eq_or_lt_of_le (show (1/2:ℝ)≤Complex.re z from hz) with h|h
    · have ha : AnalyticAt ℂ φ z := by
        simpa only [←eq_criticalBoundaryPoint_of_re h.symm] using hCritical z.im
      exact ha.meromorphicAt
    · exact hMer z h
  let F := toMeromorphicNFOn ψ U
  refine ⟨F,fun z hz => ?_,fun z hz ha => ?_⟩
  · have hzU : z∈U := hz
    apply ((meromorphicNFOn_toMeromorphicNFOn ψ U) hzU).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hM hzU]
    have hB := realPoleProduct_analyticAt p hp hz
    rcases eq_or_lt_of_le (show (1/2:ℝ)≤Complex.re z from hz) with h|h
    · have ha : AnalyticAt ℂ φ z := by
        simpa only [←eq_criticalBoundaryPoint_of_re h.symm] using hCritical z.im
      exact (hB.mul ha).meromorphicOrderAt_nonneg
    · change 0≤meromorphicOrderAt ((realPoleProduct p)*φ) z
      rw [meromorphicOrderAt_mul hB.meromorphicAt (hMer z h),realPoleProduct_order p hp hz]
      by_cases ho : meromorphicOrderAt φ z < 0
      · rw [hNeg z h ho,←WithTop.LinearOrderedAddCommGroup.coe_neg,
          ←WithTop.coe_add,add_neg_cancel,WithTop.coe_zero]
      · have hc : 0≤(((Finset.univ.filter fun j => (p j:ℂ)=z).card : ℤ):WithTop ℤ) := by
          exact_mod_cast Nat.zero_le (Finset.univ.filter fun j => (p j:ℂ)=z).card
        exact add_nonneg hc (le_of_not_gt ho)
  · have hψ : AnalyticAt ℂ ψ z := (realPoleProduct_analyticAt p hp hz).mul ha
    exact (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hM hz).trans
      (Filter.EventuallyEq.of_eq ((toMeromorphicNFAt_eq_self).mpr hψ.meromorphicNFAt))

#print axioms realPoleProduct_order
#print axioms real_logDeriv_realPoleProduct_boundary
#print axioms exists_analytic_real_pole_correction

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
