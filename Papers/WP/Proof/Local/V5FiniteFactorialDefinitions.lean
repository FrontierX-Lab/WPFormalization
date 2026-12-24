import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Topology.UniformSpace.Dini

/-! Finite simple configurations and their ordered factorial measures.
The measurable structure is induced by actual atomic measures and their Borel
set evaluations. It is deliberately not Mathlib's membership-generated sigma
algebra on `Finset α`, which is too small for an uncountable atom space. -/

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
universe u

namespace WP.V5.Local.Factorial

/-- A finite simple configuration records each atom exactly once. -/
structure Configuration (α : Type u) where
  atoms : Finset α

variable {α : Type u} [MeasurableSpace α]

/-- The genuine simple atomic counting measure of a finite configuration. -/
def Configuration.countingMeasure (q : Configuration α) : Measure α :=
  ∑ a ∈ q.atoms, Measure.dirac a

/-- Evaluation sigma algebra on finite simple point configurations. -/
instance : MeasurableSpace (Configuration α) :=
  MeasurableSpace.comap Configuration.countingMeasure inferInstance

/-- The empty configuration is an actual finite set, not a distinguished opaque object. -/
def emptyConfiguration : Configuration α := ⟨∅⟩

/-- The j-th ordered factorial measure: all ordered distinct j-tuples of atoms. -/
def orderedFactorialMeasure (q : Configuration α) (j : ℕ) : Measure (Fin j → α) := by
  classical
  letI : Fintype {t : Fin j → q.atoms // Function.Injective t} := Fintype.ofFinite _
  exact ∑ t : {t : Fin j → q.atoms // Function.Injective t},
    Measure.dirac (fun i => (t.val i).val)

/-- The expected ordered factorial measure under a configuration law. -/
def expectedFactorialMeasure (ν : Measure (Configuration α)) (j : ℕ) :
    Measure (Fin j → α) := ν.bind (fun q => orderedFactorialMeasure q j)

/-- A bounded Borel observable. No continuity restriction is imposed. -/
structure BoundedBorelObservable where
  toFun : Configuration α → ℝ
  measurable : Measurable toFun
  bounded : ∃ C : ℝ, ∀ q, |toFun q| ≤ C

instance : CoeFun (BoundedBorelObservable (α := α)) (fun _ => Configuration α → ℝ) :=
  ⟨BoundedBorelObservable.toFun⟩

/-- The actual global supremum norm appearing in the finite-difference estimate. -/
def uniformNorm (F : BoundedBorelObservable (α := α)) : ℝ :=
  sSup (Set.range fun q => |F q|)

/-- Alternating sum over the subsets of an ordered tuple. Repeated tuple entries
are permitted here; factorial measures themselves are supported on distinct entries. -/
def forwardDifference (F : Configuration α → ℝ) (j : ℕ) (a : Fin j → α) : ℝ := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset (Fin j)).powerset,
    (-1 : ℝ) ^ (j - s.card) * F ⟨s.image a⟩




/-- Total variation distance in the event-supremum convention, for finite measures.
The finite measure conditions are supplied at its theorem applications. -/
def totalVariationDistance {β : Type*} [MeasurableSpace β]
    (μ ν : Measure β) : ℝ :=
  sSup (Set.range fun B : {B : Set β // MeasurableSet B} =>
    |(μ B.val).toReal - (ν B.val).toReal|)


end WP.V5.Local.Factorial
