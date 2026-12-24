import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformRecordCosts

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset Real

lemma record_budget_uniform_length (U:ℝ)(c:ℕ)(hU:1 ≤ U)
    {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}(r:RetainedRecord p h a R)(g n:ℕ)(T:ℝ)
    (hT:0 ≤ T)(hst:3 ≤ 2*h+a+k)(hm:carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊)
    (x:Fin k→ℝ)(hx:∀i,0 ≤ x i) :
    oneRecordBudget U c r g n x ≤
      ((n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i))*
        recordCost (U*(4*Real.pi^2)) c r := by
  have hΛ : 0 ≤ ∑i,x i := sum_nonneg (fun i hi=>hx i)
  have hU0 : 0 ≤ U := by linarith
  have hp := pow_le_pow_right₀ (by linarith : (1:ℝ)≤1+∑i,x i)
    (record_length_power_budget r T hT hst hm)
  have hc : 0 ≤ (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*recordCost (U*(4*Real.pi^2)) c r*exp (∑i,x i) := by
    unfold recordCost
    positivity
  calc
    _ = ((n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*recordCost (U*(4*Real.pi^2)) c r*exp (∑i,x i))*
        (1+∑i,x i)^(k+2*(R-r.val.deficit h a)+2) := by unfold oneRecordBudget recordCost;ring
    _ ≤ ((n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*recordCost (U*(4*Real.pi^2)) c r*exp (∑i,x i))*
        (1+∑i,x i)^(2*huangOrder R T) := mul_le_mul_of_nonneg_left hp hc
    _ = _ := by ring

/-- Uniform actual carrier-kernel retained error on the weaker linear domain.
The full positive tail is still literal; all retained record errors and their
finite costs are proved and compressed into one fixed order constant. -/
theorem actual_kernel_uniform_error (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃ C:ℕ,8 ≤ C ∧ ∀{k:ℕ}(p:CarrierPattern k)(g n h a R:ℕ)(T:ℝ),
      0 ≤ T → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      3 ≤ 2*h+a+k → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
      2*R<ambientFactorialIndex g n → ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      |actualCarrierKernel G p g n h a x-
        ∑j∈Icc 1 R,retainedKernelCoefficient G p n h a R j x/(g:ℝ)^j| ≤
        patternBoundaryTail G p g n h a R x+
          (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*
            (((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
              (1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i) := by
  obtain ⟨U,hU,c,C₀,hc,hC₀,hkernel⟩ := actual_kernel_finite_error P G
  have hU0 : 0 ≤ U := by linarith
  have hβ : (1:ℝ)≤4*Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have hB : (1:ℝ)≤U*(4*Real.pi^2) := by nlinarith
  obtain ⟨D,hD,hcost⟩ := actual_record_cost_sum (U*(4*Real.pi^2)) c hB hc
  let C := max C₀ D
  have hC : 8 ≤ C := hC₀.trans (le_max_left _ _)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hDC : D ≤ C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro k p g n h a R T hT hdom hst hm hN x hx
  let ρ := huangOrder R T
  let W:ℝ := (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*(1+∑i,x i)^(2*ρ)*exp (∑i,x i)
  have hρ : 1 ≤ ρ := huang_order_pos R T
  have hR : R+1 ≤ ρ := huang_order_ge R T
  have hb := pattern_blocks_order_budget p h a R T hT hst hm
  have hdom₀ := weaker_domain_mono C₀ C R n g T (by omega) hC₀C hdom
  have hmain := hkernel p g n h a R T hdom₀ hst hN x hx
  have hΛ : 0 ≤ ∑i,x i := sum_nonneg (fun i hi=>hx i)
  have hW : 0 ≤ W := by dsimp [W];positivity
  have hsum : (∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},oneRecordBudget U c r.val g n x) ≤
      W*(∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},recordCost (U*(4*Real.pi^2)) c r.val) := by
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    exact record_budget_uniform_length U c hU r.val g n T hT hst hm x hx
  have hsumCost := hcost p h a R n ρ hst hρ hR hb
  have hpowers := full_cost_power_mono D C ρ (by omega) hρ hDC
  apply hmain.trans
  apply add_le_add le_rfl
  calc
    _ ≤ W*(∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},recordCost (U*(4*Real.pi^2)) c r.val) := hsum
    _ ≤ W*(((D*ρ:ℕ):ℝ)^(D*ρ)) := mul_le_mul_of_nonneg_left hsumCost hW
    _ ≤ W*(((C*ρ:ℕ):ℝ)^(C*ρ)) := mul_le_mul_of_nonneg_left hpowers hW
    _ = _ := by dsimp [W,ρ];ring

end WP.V5.Spectral.RetainedProof
