import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! TYPE-ONLY independent classical candidate, not an asserted theorem.
The actual cadlag functions, coordinate sigma-algebra, time changes and J1
infimum-of-uniform-errors topology are literal, not an arbitrary metric. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.Probability.SpineClassicalProposal
abbrev Time := Icc (0 : ℝ) 1

structure Path where
  val : Time → ℝ
  cadlag : IsCadlag val

instance : MeasurableSpace Path := MeasurableSpace.comap Path.val inferInstance

abbrev TimeChange := Time ≃o Time

def clockError (τ : TimeChange) : ℝ≥0∞ := ⨆ t : Time, edist (τ t).val t.val

def matchingError (x y : Path) (τ : TimeChange) : ℝ≥0∞ :=
  ⨆ t : Time, edist (x.val (τ t)) (y.val t)

def j1EDist (x y : Path) : ℝ≥0∞ :=
  ⨅ τ : TimeChange, max (clockError τ) (matchingError x y τ)

instance : TopologicalSpace Path := TopologicalSpace.generateFrom
  {U | ∃ x : Path, ∃ r : ℝ≥0∞, 0<r ∧ U={y | j1EDist y x<r}}

/-- Ordinary J1 facts to review independently; NO inhabitant/axiom is added. -/
def J1ClassicalFacts : Prop :=
  BorelSpace Path ∧ PolishSpace Path ∧
    ∀ x : ℕ → Path, ∀ y : Path,
      Tendsto x atTop (𝓝 y) ↔
        ∃ τ : ℕ → TimeChange,
          Tendsto (fun n => clockError (τ n)) atTop (𝓝 0) ∧
          Tendsto (fun n => matchingError (x n) y (τ n)) atTop (𝓝 0)

end WP.Probability.SpineClassicalProposal
