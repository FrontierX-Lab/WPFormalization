import Papers.WP.Proof.Probability.V5SpineClassicalProposal.J1Carrier
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.MarkovTargets
import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Martingale.Basic

/-! Uninhabited discrete-martingale specialization of Whitt2.1(i), with
full all-T jump and all-t optional-bracket conditions before restriction to
[0,1]. No BC label, positive variance, fixed-start or physical limit occurs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.Probability.SpineClassicalProposal

def scaledSum {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range ⌊((n+1 : ℕ) : ℝ)*t⌋₊, D i ω)/Real.sqrt ((n+1 : ℕ) : ℝ)

def scaledBracket {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range ⌊((n+1 : ℕ) : ℝ)*t⌋₊, (D i ω)^2)/((n+1 : ℕ) : ℝ)

def scaledMaxJump {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (T : ℝ) (ω : Ω) : ℝ :=
  sSup (insert 0 ((fun i : ℕ => |D i ω|) ''
    (↑(Finset.range ⌊((n+1 : ℕ) : ℝ)*T⌋₊) : Set ℕ)))/Real.sqrt ((n+1 : ℕ) : ℝ)

/-- NO inhabitant is declared. sigma0 is permitted; positivity in the paper
remains OWN. Integrability/measurability are explicit, so raw-integral
fallbacks cannot satisfy the maximal-jump or law hypotheses. -/
def WhittDiscreteTarget : Prop := J1ClassicalFacts →
  ∀ (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)],
    ∀ μ : (n : ℕ) → Measure (Ω n), (∀ n, IsProbabilityMeasure (μ n)) →
    ∀ F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)),
    ∀ D : (n : ℕ) → ℕ → Ω n → ℝ,
      (∀ n, Martingale (fun k ω => ∑ i ∈ Finset.range k, D n i ω) (F n) (μ n)) →
      ∀ X : (n : ℕ) → Ω n → Path,
        (∀ n, AEMeasurable (X n) (μ n)) →
        (∀ n ω t, (X n ω).val t=scaledSum (D n) n t.val ω) →
        ∀ σ : ℝ, 0≤σ →
          (∀ T : ℝ, 0<T → (∀ n, Integrable (scaledMaxJump (D n) n T) (μ n)) ∧
            Tendsto (fun n => ∫ ω, scaledMaxJump (D n) n T ω ∂μ n) atTop (𝓝 0)) →
          (∀ t : ℝ, 0<t → (∀ n, AEMeasurable (scaledBracket (D n) n t) (μ n)) ∧
            WP.Probability.LawConverges μ (fun n => scaledBracket (D n) n t)
              (Measure.dirac ()) (fun _ : Unit => σ^2*t)) →
          ∀ (ΩB : Type) [MeasurableSpace ΩB], ∀ νB : Measure ΩB, IsProbabilityMeasure νB →
            ∀ B : ℝ≥0 → ΩB → ℝ, IsBrownianReal B νB →
            ∀ Z : ΩB → Path, AEMeasurable Z νB →
              (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
                WP.Probability.LawConverges μ X νB Z

end WP.Probability.SpineClassicalProposal
