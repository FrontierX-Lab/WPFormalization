import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Dynamics.Ergodic.Ergodic

/-! Uninhabited generic classical candidates only. There is no actual paper
increment, angle density, variance or desired BC limit in these statements. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.Probability.SpineClassicalProposal

/-- Strong stationary minorization => centered L2 Poisson solution. -/
def DoeblinPoissonTarget : Prop :=
  ∀ {E : Type} [MeasurableSpace E] [StandardBorelSpace E],
    ∀ ν : Measure E, ∀ K : Kernel E E, [IsProbabilityMeasure ν] → [IsMarkovKernel K] →
      Kernel.Invariant K ν →
      ∀ ε : ℝ, 0<ε → ε<1 → (∀ x, ENNReal.ofReal ε • ν≤K x) →
      ∀ f : E → ℝ, Measurable f → MemLp f 2 ν → (∫ x, f x ∂ν)=0 →
        ∃ g : E → ℝ, Measurable g ∧ MemLp g 2 ν ∧ (∫ x, g x ∂ν)=0 ∧
          (∀ᵐ x ∂ν, g x-(∫ y, g y ∂K x)=f x) ∧
          eLpNorm g 2 ν≤ENNReal.ofReal (1/ε)*eLpNorm f 2 ν

def stationaryHistoryKernel {E : Type} [MeasurableSpace E] (K : Kernel E E) (n : ℕ) :
    Kernel (Finset.Iic n → E) E :=
  K.comap (fun p => p ⟨n,by simp⟩) (measurable_pi_apply _)

instance {E : Type} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (stationaryHistoryKernel K n) := by
  unfold stationaryHistoryKernel
  infer_instance

def leftShift {E : Type} (x : ℕ → E) : ℕ → E := fun n => x (n+1)

/-- Actual stationary IT path; any fixed finite-step uniform minorization is
allowed. NO stationary-path or ergodicity conclusion is a Source field. -/
def DoeblinShiftErgodicTarget : Prop :=
  ∀ {E : Type} [MeasurableSpace E] [StandardBorelSpace E],
    ∀ ν : Measure E, ∀ K : Kernel E E, [IsProbabilityMeasure ν] → [IsMarkovKernel K] →
      Kernel.Invariant K ν →
      ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0<ε → ε≤1 →
        (∀ x, ENNReal.ofReal ε • ν≤(K^m) x) →
          Ergodic leftShift (Kernel.trajMeasure ν (stationaryHistoryKernel K))

end WP.Probability.SpineClassicalProposal
