import Math.Probability.FiniteMeasureTopology
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Joint bounded continuous parameter pairings of finite measures

A bounded continuous test on the product depends continuously on both its
parameter and the finite measure. The probability-measure statement follows
from continuity of Dirac laws and products. Adding a fixed unit atom before
normalization gives one formula valid also at the zero finite measure.
-/

noncomputable section
namespace WP.Probability

open MeasureTheory Filter Set TopologicalSpace
open scoped NNReal BoundedContinuousFunction _root_.Topology

variable {A E : Type*} [TopologicalSpace A] [TopologicalSpace E]
  [MeasurableSpace A] [MeasurableSpace E] [BorelSpace A] [BorelSpace E]
  [SecondCountableTopology A] [SecondCountableTopology E]
  [PseudoMetrizableSpace A] [PseudoMetrizableSpace E]

omit [SecondCountableTopology A] [PseudoMetrizableSpace A] [PseudoMetrizableSpace E] in
/-- A Dirac first factor evaluates the parameter of the bounded product test. -/
theorem integral_diracProba_prod_parameter (g : (A × E) →ᵇ ℝ)
    (a : A) (μ : ProbabilityMeasure E) :
    (∫ p, g p ∂((diracProba a).prod μ : Measure (A × E))) =
      ∫ x, g (a, x) ∂(μ : Measure E) := by
  change (∫ p, g p ∂(Measure.dirac a).prod (μ : Measure E)) = _
  rw [Measure.dirac_prod]
  exact integral_map_of_stronglyMeasurable measurable_prodMk_left g.continuous.stronglyMeasurable

/-- Joint integration of a bounded continuous parameter test against probability laws. -/
theorem continuous_integral_parameter_probabilityMeasure (g : (A × E) →ᵇ ℝ) :
    Continuous (fun p : A × ProbabilityMeasure E => ∫ x, g (p.1, x) ∂(p.2 : Measure E)) := by
  have hp : Continuous (fun p : A × ProbabilityMeasure E => (diracProba p.1).prod p.2) :=
    ProbabilityMeasure.continuous_prod.comp
      ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd)
  have hi := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hp
  simpa only [Function.comp_def, integral_diracProba_prod_parameter] using hi

omit [TopologicalSpace E] [BorelSpace E] [SecondCountableTopology E]
  [PseudoMetrizableSpace E] in
private theorem integral_eq_mass_mul_normalize_general [Nonempty E]
    (μ : FiniteMeasure E) (f : E → ℝ) :
    (∫ x, f x ∂(μ : Measure E)) =
      (μ.mass : ℝ) * ∫ x, f x ∂(μ.normalize : Measure E) := by
  have hmeasure : (μ : Measure E) = μ.mass • (μ.normalize : Measure E) :=
    congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize
  rw [hmeasure, integral_smul_nnreal_measure]
  rfl

/-- Joint integration of a bounded continuous parameter test against finite measures,
with the original weak topology and including the zero measure. -/
theorem continuous_integral_parameter_finiteMeasure (g : (A × E) →ᵇ ℝ) :
    Continuous (fun p : A × FiniteMeasure E => ∫ x, g (p.1, x) ∂(p.2 : Measure E)) := by
  cases isEmpty_or_nonempty E with
  | inl h =>
    let := h
    have he (p : A × FiniteMeasure E) :
        (∫ x, g (p.1, x) ∂(p.2 : Measure E)) = 0 := by
      rw [show (p.2 : Measure E) = 0 from Subsingleton.elim _ _, integral_zero_measure]
    simpa only [he] using (continuous_const : Continuous (fun _ : A × FiniteMeasure E => (0 : ℝ)))
  | inr h =>
    let := h
    let e : E := Classical.arbitrary E
    have hc : Continuous (fun p : A × FiniteMeasure E =>
        finiteMeasureCoordinates e p.2) :=
      (continuous_finiteMeasureCoordinates e).comp continuous_snd
    have hi : Continuous (fun p : A × FiniteMeasure E =>
        ∫ x, g (p.1, x) ∂((p.2 + finiteMeasureAnchor e).normalize : Measure E)) :=
      (continuous_integral_parameter_probabilityMeasure g).comp
        (continuous_fst.prodMk hc.snd)
    have hm : Continuous (fun p : A × FiniteMeasure E =>
        ((p.2 + finiteMeasureAnchor e).mass : ℝ)) :=
      NNReal.continuous_coe.comp hc.fst
    have he : Continuous (fun p : A × FiniteMeasure E => g (p.1, e)) :=
      g.continuous.comp (continuous_fst.prodMk continuous_const)
    have hid (p : A × FiniteMeasure E) :
        ((p.2 + finiteMeasureAnchor e).mass : ℝ) *
            (∫ x, g (p.1, x) ∂((p.2 + finiteMeasureAnchor e).normalize : Measure E)) - g (p.1, e) =
          ∫ x, g (p.1, x) ∂(p.2 : Measure E) := by
      rw [← integral_eq_mass_mul_normalize_general, FiniteMeasure.toMeasure_add]
      let f : E →ᵇ ℝ := g.compContinuous ⟨fun x => (p.1, x), continuous_const.prodMk continuous_id⟩
      have hfp : Integrable (fun x => g (p.1, x)) (p.2 : Measure E) := f.integrable _
      have hfa : Integrable (fun x => g (p.1, x)) (finiteMeasureAnchor e : Measure E) := f.integrable _
      rw [integral_add_measure hfp hfa]
      have hd : (∫ x, g (p.1, x) ∂(finiteMeasureAnchor e : Measure E)) = g (p.1, e) := by
        exact integral_dirac' _ _ f.continuous.stronglyMeasurable
      rw [hd, add_sub_cancel_right]
    have hfinal : Continuous (fun p : A × FiniteMeasure E =>
        ((p.2 + finiteMeasureAnchor e).mass : ℝ) *
          (∫ x, g (p.1, x) ∂((p.2 + finiteMeasureAnchor e).normalize : Measure E)) - g (p.1, e)) :=
      (hm.mul hi).sub he
    simpa only [hid] using hfinal

end WP.Probability
