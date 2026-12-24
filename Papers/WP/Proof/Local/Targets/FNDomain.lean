import Papers.WP.Proof.Statements.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Only the actual coordinate domain and coordinate measure are defined.
There is no arbitrary decoder presented as a marked hyperbolic surface, no
mapping-class quotient, and no claimed identification with G.wpMeasure. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Local.Statements

/-- Correct stable-type dimension, including genus zero. Subtraction is done
after adding n; `3*g - 3 + n` in Nat would be wrong at g=0. -/
def pantsDimension (g n : ℕ) : ℕ := 3 * g + n - 3

theorem pantsDimension_cast (g n : ℕ) (hs : WP.Stable g n) :
    (pantsDimension g n : ℝ) = 3 * (g : ℝ) - 3 + (n : ℝ) := by
  have hn : 3 ≤ 3 * g + n := by
    dsimp [WP.Stable] at hs
    omega
  have he : pantsDimension g n + 3 = 3 * g + n := Nat.sub_add_cancel hn
  have hr := congrArg (fun k : ℕ => (k : ℝ)) he
  push_cast at hr
  linarith

abbrev FNCoordinateSpace (g n : ℕ) :=
  (Fin (pantsDimension g n) → ℝ) × (Fin (pantsDimension g n) → ℝ)

def fnPositiveCone (g n : ℕ) : Set (FNCoordinateSpace g n) :=
  {p | ∀ i, 0 < p.1 i}

/-- Actual Lebesgue coordinate measure restricted to positive pants lengths.
Identifying this with a Teichmüller symplectic measure remains unimplemented. -/
def fnCoordinateMeasure (g n : ℕ) : Measure (FNCoordinateSpace g n) :=
  volume.restrict (fnPositiveCone g n)

/-- Physical twist length: a full Dehn twist changes τ_i by ℓ_i, rather than
by an angle or by a universal constant. This is only the coordinate formula. -/
def fullTwistCoordinates (g n : ℕ) (i : Fin (pantsDimension g n))
    (p : FNCoordinateSpace g n) : FNCoordinateSpace g n :=
  (p.1, Function.update p.2 i (p.2 i + p.1 i))

end WP.V5.Local.Statements
