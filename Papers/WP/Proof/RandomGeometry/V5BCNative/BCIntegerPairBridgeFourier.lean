import Papers.WP.Proof.RandomGeometry.V5BCNative.BCIntegerBridgeFourier

/-! Lattice inversion on both coordinates of a joint integer increment.
The coordinates may be dependent at each vertex. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval BigOperators

namespace WP.V5.Brownian.BC

/-- The product lattice phase at a pair of integer displacements. -/
def integerPairBridgePhase (z : ℤ × ℤ) (t : ℝ × ℝ) : ℂ :=
  integerBridgePhase z.1 t.1 * integerBridgePhase z.2 t.2

@[simp] theorem norm_integerPairBridgePhase (z : ℤ × ℤ) (t : ℝ × ℝ) :
    ‖integerPairBridgePhase z t‖ = 1 := by
  simp [integerPairBridgePhase]

/-- Uniform Lebesgue integration window of one lattice period. -/
def integerBridgeFourierWindow : Measure ℝ := volume.restrict (uIoc (-Real.pi) Real.pi)

private instance integerBridgeFourierWindow_finite : IsFiniteMeasure integerBridgeFourierWindow :=
  ⟨by
    have hOrder : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp [integerBridgeFourierWindow, Set.uIoc_of_le hOrder, Real.volume_Ioc]⟩

private theorem integerBridgeFourierWindow_integral (m : ℤ) :
    (∫ t, integerBridgePhase m t ∂integerBridgeFourierWindow) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hOrder : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [integerBridgeFourierWindow, Set.uIoc_of_le hOrder, ← intervalIntegral.integral_of_le hOrder]
  exact integral_integerBridgePhase m

/-- The joint lattice character of the original one-step mark law. -/
def integerPairBridgeCharacteristic {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (step : A → ℤ × ℤ) (t : ℝ × ℝ) : ℂ := ∫ x, integerPairBridgePhase (step x) t ∂μ

/-- The joint character of a sum of independent original marks. -/
theorem integerPairBridgeCharacteristic_sum_pi {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] (step : A → ℤ × ℤ) (t : ℝ × ℝ) :
    (∫ x : Fin n → A, integerPairBridgePhase (∑ i, step (x i)) t ∂(Measure.pi fun _ => μ)) =
      (integerPairBridgeCharacteristic μ step t) ^ n := by
  have hPhase (x : Fin n → A) : integerPairBridgePhase (∑ i, step (x i)) t =
      ∏ i, integerPairBridgePhase (step (x i)) t := by
    simp only [integerPairBridgePhase, Prod.fst_sum, Prod.snd_sum, integerBridgePhase,
      Int.cast_sum, Finset.sum_mul, Complex.exp_sum, Finset.prod_mul_distrib]
  simp_rw [hPhase]
  rw [integral_fin_nat_prod_eq_prod (fun (_ : Fin n) (x : A) => integerPairBridgePhase (step x) t)]
  simp [integerPairBridgeCharacteristic]

private theorem integerPairBridgePhase_add (a b : ℤ × ℤ) (t : ℝ × ℝ) :
    integerPairBridgePhase (a + b) t = integerPairBridgePhase a t * integerPairBridgePhase b t := by
  simp only [integerPairBridgePhase, Prod.fst_add, Prod.snd_add, integerBridgePhase,
    Int.cast_add, add_mul, Complex.exp_add]
  ring

set_option maxHeartbeats 800000 in
-- Fubini elaborates a product of two interval restrictions and the finite product law.
/-- Exact Fourier inversion for the joint displacement of an independent
integer-pair mark word. -/
theorem integerPairBridge_probability_fourier {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    (step : A → ℤ × ℤ) (b : ℤ × ℤ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    (∫ t, (integerPairBridgeCharacteristic μ step t) ^ n * integerPairBridgePhase (-b) t
      ∂(integerBridgeFourierWindow.prod integerBridgeFourierWindow)) =
      ν.real {x | ∑ i, step (x i) = b} • ((2 * Real.pi : ℂ) ^ 2) := by
  classical
  intro ν
  let X := Fin n → A
  let S (x : X) : ℤ × ℤ := ∑ i, step (x i)
  let E : Set X := {x | S x = b}
  let F (t : ℝ × ℝ) (x : X) := integerPairBridgePhase (S x - b) t
  let ρ := integerBridgeFourierWindow.prod integerBridgeFourierWindow
  have hE : MeasurableSet E := E.to_countable.measurableSet
  have hF : Measurable (Function.uncurry F) := by
    have h₁ : Measurable (fun x : X => (((S x - b).1 : ℤ) : ℂ)) := measurable_of_countable _
    have h₂ : Measurable (fun x : X => (((S x - b).2 : ℤ) : ℂ)) := measurable_of_countable _
    have hExp (d : X → ℂ) (coord : ℝ × ℝ → ℝ)
        (hd : Measurable d) (hc : Measurable coord) :
        Measurable (fun p : (ℝ × ℝ) × X => Complex.exp (d p.2 * coord p.1 * Complex.I)) :=
      have hCoord := Complex.continuous_ofReal.measurable.comp (hc.comp measurable_fst)
      Complex.continuous_exp.measurable.comp
        (((hd.comp measurable_snd).mul hCoord).mul measurable_const)
    exact (hExp _ Prod.fst h₁ measurable_fst).mul (hExp _ Prod.snd h₂ measurable_snd)
  have hInt : Integrable (Function.uncurry F) (ρ.prod ν) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
      simp [Function.uncurry, F])
  have hInside (t : ℝ × ℝ) : (∫ x, F t x ∂ν) =
      (integerPairBridgeCharacteristic μ step t) ^ n * integerPairBridgePhase (-b) t := by
    calc
      (∫ x, F t x ∂ν) =
          ∫ x : X, integerPairBridgePhase (S x) t * integerPairBridgePhase (-b) t ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          integerPairBridgePhase_add (S x) (-b) t)
      _ = _ := by rw [integral_mul_const, integerPairBridgeCharacteristic_sum_pi]
  have hOut (x : X) : (∫ t, F t x ∂ρ) = E.indicator (fun _ => (2 * Real.pi : ℂ) ^ 2) x := by
    change (∫ t, integerBridgePhase (S x - b).1 t.1 * integerBridgePhase (S x - b).2 t.2
      ∂ρ) = _
    rw [integral_prod_mul, integerBridgeFourierWindow_integral,
      integerBridgeFourierWindow_integral]
    by_cases h : S x = b
    · simp [E, h, Set.indicator, pow_two]
    · have hNot : (S x - b).1 ≠ 0 ∨ (S x - b).2 ≠ 0 := by
        by_contra! hZero
        exact h (sub_eq_zero.mp (Prod.ext hZero.1 hZero.2))
      rcases hNot with h₁ | h₂
      · rw [ite_eq_right h₁, zero_mul]
        simp [E, h, Set.indicator]
      · rw [ite_eq_right h₂, mul_zero]
        simp [E, h, Set.indicator]
  change (∫ t, (integerPairBridgeCharacteristic μ step t) ^ n *
    integerPairBridgePhase (-b) t ∂ρ) = _
  simp_rw [← hInside]
  rw [integral_integral_swap hInt]
  simp_rw [hOut]
  exact integral_indicator_const _ hE

end WP.V5.Brownian.BC
