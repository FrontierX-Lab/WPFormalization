import Papers.WP.Proof.Local.MarkedSumTaylor

/-! Integrate the even moment inequality before convolving the increments. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.SpatialSum

def cost (n : ℕ) (μ : Measure ℝ) := ∫ y, |y| ^ 2 + |y| ^ (n+2) ∂μ

theorem cost_nonneg (n : ℕ) (μ : Measure ℝ) : 0 ≤ cost n μ :=
  integral_nonneg fun _ => by positivity

def potential (n : ℕ) (v : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 + |v| ^ (n+2))

structure Controlled (n : ℕ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  first : Integrable (fun y => y) μ
  centered : ∫ y, y ∂μ = 0
  second : Integrable (fun y => |y| ^ 2) μ
  high : Integrable (fun y => |y| ^ (n+2)) μ

theorem potential_step {n : ℕ} (hn : Even (n + 2))
    {μ : Measure ℝ} (hμ : Controlled n μ) (x : ℝ) :
    (∫⁻ y, potential n (x+y) ∂μ) ≤
      potential n x * ENNReal.ofReal (Real.exp (2 ^ (n+2) * cost n μ)) := by
  have := hμ.prob
  let X := 1 + |x| ^ (n+2)
  let A := ((n+2 : ℕ) : ℝ) * x ^ (n+1)
  let F (y : ℝ) := |y| ^ 2 + |y| ^ (n+2)
  have hF : Integrable F μ := hμ.second.add hμ.high
  let G (y : ℝ) := X + A * y + X * 2 ^ (n+2) * F y
  have hG : Integrable G μ :=
    ((integrable_const X).add (hμ.first.const_mul A)).add (hF.const_mul _)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have ht (y : ℝ) : 1 + |x+y| ^ (n+2) ≤ G y := taylor_upper x y n hn
  have hp : 0 ≤ᵐ[μ] G :=
    ae_of_all _ fun y => le_trans (by change 0 ≤ (1 : ℝ) + _; positivity) (ht y)
  refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (ht y)) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hG hp,potential,← ENNReal.ofReal_mul hX]
  apply ENNReal.ofReal_le_ofReal
  unfold G
  have hA : Integrable (fun y => X + A * y) μ :=
    (integrable_const X).add (hμ.first.const_mul A)
  rw [integral_add hA (hF.const_mul _),
    integral_add (integrable_const X) (hμ.first.const_mul A),integral_const_mul,hμ.centered,
    integral_const_mul,integral_const,probReal_univ,one_smul]
  change X + A * 0 + X * 2 ^ (n+2) * cost n μ ≤ _
  exact le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hX)

end WP.V5.Brownian.BC.OrdinaryOffspring.SpatialSum
