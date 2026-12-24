import Papers.WP.Proof.Spectral.PattersonSullivan.ActualSupersolutionSpectrum
import Papers.WP.Proof.Spectral.PattersonSullivan.OrbitPotentialLaplacian
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The orbital supersolutions give the Patterson–Sullivan lower bound for the
original closed quotient Laplacian. -/

noncomputable section
set_option autoImplicit false

open Filter InnerProductSpace MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.PattersonSullivan

open WP.Geometry.HyperbolicModel WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.HeckePoincareProof WP.V5.Spectral.OperatorFormCore
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- The actual surface Hilbert space contains a nonzero bounded ball indicator. -/
theorem actual_quotient_L2_nontrivial : Nontrivial (ActualOperator.H G) := by
  let x := OrbitSurface.projection G UpperHalfPlane.I
  let B := Metric.ball x 1
  let μ := ActualPDE.surfaceArea G
  have hPos : 0 < μ B :=
    Metric.isOpen_ball.measure_pos _ ⟨x, Metric.mem_ball_self zero_lt_one⟩
  have hFin : μ B ≠ ⊤ := measure_ball_lt_top.ne
  let f : ActualOperator.H G :=
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet hFin (1 : ℂ)
  have hNorm := norm_indicatorConstLp (μ := μ) (p := 2) (hs := Metric.isOpen_ball.measurableSet)
    (hμs := hFin) (c := (1 : ℂ)) (by norm_num) (by norm_num)
  have hReal : 0 < μ.real B := ENNReal.toReal_pos hPos.ne' hFin
  have hf : 0 < ‖f‖ := by
    change 0 < ‖indicatorConstLp 2 Metric.isOpen_ball.measurableSet hFin (1 : ℂ)‖
    rw [hNorm]
    exact mul_pos (by simp) (Real.rpow_pos_of_pos hReal _)
  exact nontrivial_of_ne f 0 (norm_ne_zero_iff.mp hf.ne')

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
private theorem continuous_quotientOrbitPotential {s : ℝ} (hs : 0 ≤ s)
    (hS : liftPoincareConverges G s) : Continuous (quotientOrbitPotential G s) := by
  apply (OrbitSurface.continuous_iff G _).mpr
  simpa only [Function.comp_def, quotientOrbitPotential_projection] using
    orbitPotential_continuous G hs hS

/-- Every convergent orbital series of exponent between zero and one bounds the
bottom of the original real spectrum. -/
theorem orbital_parameter_mul_le_spectralBottom
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph G))
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hS : liftPoincareConverges G s) :
    s * (1 - s) ≤ sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian G hG)) := by
  let : Nontrivial (ActualOperator.H G) := actual_quotient_L2_nontrivial G
  let φ := quotientOrbitPotential G s
  let ψ := quotientOrbitPotential G (s + 2)
  let w (q : ActualPDE.Surface G) := s * (1 - s) * φ q + s * (s + 1) * ψ q
  have hS₂ : liftPoincareConverges G (s + 2) := liftPoincareConverges_mono hS (by linarith)
  have hPos₂ : ∀ q, 0 < ψ q := quotientOrbitPotential_pos G (by linarith) hS₂
  have hw : Continuous w :=
    (continuous_const.mul (continuous_quotientOrbitPotential G hs hS)).add
      (continuous_const.mul (continuous_quotientOrbitPotential G (by linarith) hS₂))
  have hΔ (z : ℍ) :
      ActualPDE.positiveHyperbolicExpression G (fun q => (φ q : ℂ)) z =
        (w (OrbitSurface.projection G z) : ℂ) := by
    simpa only [φ, ψ, w, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add] using
      positiveHyperbolicExpression_quotientOrbitPotential hs hS z
  exact ActualOperator.actual_spectralBottom_ge_of_positive_supersolution G hG φ w
    (quotientOrbitPotential_pos G hs hS) (quotientOrbitPotential_lift_contDiffOn hs hS) hw hΔ
    (s * (1 - s)) (mul_nonneg hs (sub_nonneg.mpr hs₁))
    (fun q => le_add_of_nonneg_right (mul_nonneg (mul_nonneg hs (by linarith)) (hPos₂ q).le))

/-- The Patterson–Sullivan formula is a lower bound on the original Laplacian. -/
theorem patterson_sullivan_lower_bound
    (Γ : SurfaceGroup) (l : SL2Lift Γ.val.group)
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group)) :
    (if surfaceCriticalExponent Γ ≤ 1 / 2 then (1 / 4 : ℝ)
      else surfaceCriticalExponent Γ * (1 - surfaceCriticalExponent Γ)) ≤
        sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hG)) := by
  let d := max (1 / 2 : ℝ) (surfaceCriticalExponent Γ)
  have hd₀ : 0 ≤ d := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _)
  have hd₁ : d ≤ 1 := max_le (by norm_num) (surfaceCriticalExponent_le_one Γ l)
  have hForm : (if surfaceCriticalExponent Γ ≤ 1 / 2 then (1 / 4 : ℝ)
      else surfaceCriticalExponent Γ * (1 - surfaceCriticalExponent Γ)) = d * (1 - d) := by
    split_ifs with h
    · rw [show d = 1 / 2 from max_eq_left h]
      norm_num
    · rw [show d = surfaceCriticalExponent Γ from max_eq_right (le_of_not_ge h)]
  rw [hForm]
  by_cases hd : d = 1
  · let : Nontrivial (ActualOperator.H l.group) := actual_quotient_L2_nontrivial l.group
    let A := ActualOperator.laplacian l.group hG
    have hSelf := ActualOperator.laplacian_selfAdjoint l.group hG
    have hClosed := ActualOperator.laplacian_isClosed l.group hG
    have hNonneg := ActualOperator.laplacian_nonnegative l.group hG
    have hLeast := nonnegative_realSpectrum_isLeast A hSelf hClosed hNonneg
    simpa only [hd, sub_self, mul_zero, Set.mem_Ici] using
      nonnegative_selfAdjoint_realSpectrum_subset A hSelf hClosed hNonneg hLeast.1
  let s (n : ℕ) := d + (1 - d) / (n + 1 : ℝ)
  have hDiv (n : ℕ) : 0 < (1 - d) / (n + 1 : ℝ) :=
    div_pos (sub_pos.mpr (lt_of_le_of_ne hd₁ hd)) (by positivity)
  have hs (n : ℕ) : surfaceCriticalExponent Γ < s n :=
    (le_max_right _ _).trans_lt (lt_add_of_pos_right _ (hDiv n))
  have hs₁ (n : ℕ) : s n ≤ 1 := by
    have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hd₁) zero_lt_one hn
    dsimp only [s]
    rw [div_one] at h
    linarith
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hQ : Tendsto (fun n : ℕ => (1 - d) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hLim : Tendsto s atTop (𝓝 d) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := d)).add hQ
  apply le_of_tendsto (hLim.mul (tendsto_const_nhds.sub hLim))
  exact Eventually.of_forall fun n =>
    orbital_parameter_mul_le_spectralBottom l.group hG
      (hd₀.trans (le_add_of_nonneg_right (hDiv n).le)) (hs₁ n)
      (liftPoincareConverges_above Γ l (hs n))

#print axioms orbital_parameter_mul_le_spectralBottom
#print axioms patterson_sullivan_lower_bound

end WP.V5.Spectral.PattersonSullivan
