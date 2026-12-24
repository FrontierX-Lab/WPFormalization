import Papers.WP.Proof.Spectral.RegularizedHeatSource.DigammaParabolicIntegral
import Mathlib.Analysis.PSeries

/-! Polynomial control of the literal real digamma density for the
original compact Fourier tests and their Gaussian limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- The original real digamma term has at most quadratic growth along
the physical critical-frequency real axis. -/
theorem original_digamma_polynomial_bound :
    ∃ C : ℝ,0≤C ∧ ∀ r : ℝ,
      |(Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2|≤C*(1+r^2) := by
  let M := ∑' j : ℕ,(((j:ℝ)+1)^3)⁻¹
  let a := Real.log 2-Real.eulerMascheroniConstant
  have hM₀ : 0≤M := tsum_nonneg fun j => by positivity
  have hM : Summable (fun j : ℕ => (((j:ℝ)+1)^3)⁻¹) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by decide : (1:ℕ)<3))
  refine ⟨M+|a|,add_nonneg hM₀ (abs_nonneg _),?_⟩
  intro r
  let F (j : ℕ) := (((j:ℝ)+1)⁻¹-(((((j:ℝ)+1:ℝ):ℂ)+Complex.I*(r:ℂ))⁻¹).re)
  let v := (Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.eulerMascheroniConstant
  have hF (j : ℕ) : F j=r^2/(((j:ℝ)+1)*(((j:ℝ)+1)^2+r^2)) := by
    let x := (j:ℝ)+1
    have hx : 0<x := by dsimp [x]; positivity
    have hp : 0<x^2+r^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg r)
    change x⁻¹-(((x:ℂ)+Complex.I*(r:ℂ))⁻¹).re=_
    rw [Complex.inv_re]
    have h₁ : ((x:ℂ)+Complex.I*(r:ℂ)).re=x := by simp [Complex.add_re,Complex.mul_re]
    have h₂ : ((x:ℂ)+Complex.I*(r:ℂ)).im=r := by simp [Complex.add_im,Complex.mul_im]
    rw [Complex.normSq_apply,h₁,h₂]
    change x⁻¹-x/(x*x+r*r)=r^2/(x*(x^2+r^2))
    rw [←pow_two,←pow_two]
    field_simp [hx.ne',hp.ne']
    ring
  have hF₀ (j : ℕ) : 0≤F j := by rw [hF]; positivity
  have hFB (j : ℕ) : F j≤r^2*(((j:ℝ)+1)^3)⁻¹ := by
    rw [hF,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
    have h := mul_nonneg (show 0≤(j:ℝ)+1 by positivity) (sq_nonneg r)
    nlinarith only [h]
  have hLim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n+1),F j) atTop (𝓝 v) :=
    tendsto_real_digamma_positive_reciprocal_differences r
  have hv₀ : 0≤v := ge_of_tendsto hLim (Eventually.of_forall fun _ => Finset.sum_nonneg fun j _ => hF₀ j)
  have hv : v≤r^2*M := le_of_tendsto hLim (Eventually.of_forall fun n => calc
    _ ≤ ∑ j ∈ Finset.range (n+1),r^2*(((j:ℝ)+1)^3)⁻¹ := Finset.sum_le_sum fun j _ => hFB j
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hM.sum_le_tsum _ (fun j _ => by positivity)) (sq_nonneg r))
  have hEq : (Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2=v+a := by dsimp [v,a]; ring
  rw [hEq]
  apply (abs_add_le v a).trans
  rw [abs_of_nonneg hv₀]
  have hp := mul_nonneg (abs_nonneg a) (sq_nonneg r)
  nlinarith only [hv,hM₀,hp]

end WP.V5.Stage1.RegularizedHeat
