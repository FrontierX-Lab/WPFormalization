import Papers.WP.Proof.Comparison.LinearChildren
/-! Actual finite-walk definitions from the initialized target leaf. Two ordinary
finite sums are byte-extracted; two recursive functions use explicit Nat.rec,
with the exact original zero/successor equations proved by rfl below. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Set Filter
open scoped BigOperators Topology
local instance (x : ComparisonState) : Decidable x.terminal := Classical.propDecidable _

/-- Actual total linear weight, before probability normalization. -/
def linearMass (Y : ℝ) (x : ComparisonState) : ℝ := ∑ i, x.linearWeight Y i

/-- Actual normalized finite linear transition weights at a nonterminal state. -/
def linearProbability (Y : ℝ) (x : ComparisonState) (i : x.linearIndex) : ℝ :=
  x.linearWeight Y i / linearMass Y x

/-- The original finite weighted expectation, written with an explicit Nat.rec
so no unsafe runtime recursion helper is generated. Its defining equations
below are literally the original source equations. -/
def massTerminalExpectation (Y : ℝ) : ℕ → (ComparisonState → ℝ) → ComparisonState → ℝ :=
  Nat.rec (motive := fun _ => (ComparisonState → ℝ) → ComparisonState → ℝ)
    (fun f x => f x)
    (fun _ previous f x => if x.terminal then f x else
      ∑ i, x.linearWeight Y i * previous f (x.linearChild i))

/-- The same original barrier survival, with an explicit ordinary Nat.rec. -/
def linearBarrierSurvival (Y : ℝ) : ℕ → ℝ → ComparisonState → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ComparisonState → ℝ)
    (fun b x => if (x.zeroCount:ℝ) ≤ b then 1 else 0)
    (fun _ previous b x => if (x.zeroCount:ℝ) ≤ b then
      if x.terminal then 1 else
        ∑ i, linearProbability Y x i * previous b (x.linearChild i)
      else 0)

lemma massTerminalExpectation_zero (Y : ℝ) (f : ComparisonState → ℝ) (x : ComparisonState) :
    massTerminalExpectation Y 0 f x = f x := rfl
lemma massTerminalExpectation_succ (Y : ℝ) (n : ℕ) (f : ComparisonState → ℝ) (x : ComparisonState) :
    massTerminalExpectation Y (n+1) f x = if x.terminal then f x else
      ∑ i, x.linearWeight Y i * massTerminalExpectation Y n f (x.linearChild i) := rfl
lemma linearBarrierSurvival_zero (Y b : ℝ) (x : ComparisonState) :
    linearBarrierSurvival Y 0 b x = if (x.zeroCount:ℝ) ≤ b then 1 else 0 := rfl
lemma linearBarrierSurvival_succ (Y : ℝ) (n : ℕ) (b : ℝ) (x : ComparisonState) :
    linearBarrierSurvival Y (n+1) b x = if (x.zeroCount:ℝ) ≤ b then
      if x.terminal then 1 else
        ∑ i, linearProbability Y x i * linearBarrierSurvival Y n b (x.linearChild i)
      else 0 := rfl

end WP.V5.Task2.Foundations
