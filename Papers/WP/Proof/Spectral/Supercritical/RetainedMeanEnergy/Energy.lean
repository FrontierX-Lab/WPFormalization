import Papers.WP.Proof.Spectral.Supercritical.RetainedMeanEnergy.WeightedNorm

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators
namespace WP.V5.Stage1.RetainedMeanEnergy

/-- The paper's retained-mean energy estimate, from the actual edge
residuals and physical retained rate bound, with EXACT B=(1+sqrt(2tauT))². -/
theorem retained_mean_energy_bound {I : Type*} [Fintype I]
    (k W : I → ℝ) (hk : ∀i,0≤k i) (tau T E : ℝ)
    (htau : 0≤tau) (hT : 0≤T) (hE : 0≤E) (hret : ∀i,k i≤tau*W i)
    (a0 : ℂ) (a p q : I → ℂ)
    (hcollar : (∑i,k i*‖p i-q i‖^2)≤E)
    (htrace : (∑i,W i*(‖p i-a0‖^2+‖q i-a i‖^2))≤T*E) :
    (∑i,k i*‖a i-a0‖^2)≤(1+Real.sqrt (2*tau*T))^2*E := by
  let x:=fun i=>q i-p i
  let y:=fun i=>(p i-a0)-(q i-a i)
  have hx : (∑i,k i*‖x i‖^2)≤E := by
    convert hcollar using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [x]
    rw [norm_sub_rev]
  have herr (i : I) : 0≤‖p i-a0‖^2+‖q i-a i‖^2:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy : (∑i,k i*‖y i‖^2)≤(2*tau*T)*E := by
    calc
      _≤∑i,2*k i*(‖p i-a0‖^2+‖q i-a i‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_left (norm_sub_sq_two (p i-a0) (q i-a i)) (hk i)).trans_eq (by ring)
      _≤∑i,2*tau*W i*(‖p i-a0‖^2+‖q i-a i‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hret i) (by norm_num : (0:ℝ)≤2)) (herr i)
        convert hh using 1
        ring
      _=2*tau*(∑i,W i*(‖p i-a0‖^2+‖q i-a i‖^2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _≤2*tau*(T*E) := mul_le_mul_of_nonneg_left htrace (mul_nonneg (by norm_num) htau)
      _=(2*tau*T)*E := by ring
  have hc : 0≤2*tau*T:=mul_nonneg (mul_nonneg (by norm_num) htau) hT
  have hh:=finite_weighted_minkowski k hk x y E ((2*tau*T)*E) hE (mul_nonneg hc hE) hx hy
  have halg : (Real.sqrt E+Real.sqrt ((2*tau*T)*E))^2=(1+Real.sqrt (2*tau*T))^2*E := by
    rw [Real.sqrt_mul hc]
    calc
      _=((1+Real.sqrt (2*tau*T))*Real.sqrt E)^2 := by ring
      _=_ := by rw [mul_pow,Real.sq_sqrt hE]
  rw [halg] at hh
  have hsum : (∑i,k i*‖a i-a0‖^2)=∑i,k i*‖x i+y i‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    dsimp only [x,y]
    abel
  rw [hsum]
  exact hh

end WP.V5.Stage1.RetainedMeanEnergy
