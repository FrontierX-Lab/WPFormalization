import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFiniteValues

/-! The finite product in a change of moving symbols is the localized integral
of a difference of smooth potentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

open MeasureTheory Metric

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n k l u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p q : Data x k l} {D : Cut F 3 u} {E : Cut F 2 v}

/-- The regularized simple divisor in a chosen disk coordinate. -/
structure Disk (z : ℂ) where
  radius : ℝ
  positive : 0 < radius
  unit : ℂ → ℂ
  holomorphic : AnalyticOnNhd ℂ unit (closedBall 0 radius)
  nonzero : ∀ w ∈ closedBall 0 radius, unit w ≠ 0
  center : unit 0 = z

def Disk.test {z : ℂ} (T : Disk z) (f : ℂ → ℝ) : ℝ :=
  ∫ w, Radial.zeroForm T.radius w ![1, Complex.I] * f w

theorem Disk.value {z : ℂ} (T : Disk z) (f : ℂ → ℝ)
    (he : ∀ w ∈ closedBall 0 T.radius, f w = Real.log (Complex.normSq (T.unit w))) :
    T.test f = Real.log (Complex.normSq z) := by
  rw [test, Radial.zeroForm_test T.positive T.holomorphic T.nonzero he, T.center]

/-- The quotient of the two rational sections is a unit on the auxiliary disks.
Each disk has its own radius. There is no relation between coordinates on disjoint disks. -/
structure Disks {a b : ℕ} (p q : Data x k l) (B : Cut F a b) (X : Type) where
  piece : ∀ i, Disk (relative p q B i)
  chart : Fin b → ℂ → X

namespace Disks

variable {a b : ℕ} {B : Cut F a b} {X : Type} (T : Disks p q B X)

def test (f : X → ℝ) := ∑ i, (T.piece i).test (f ∘ T.chart i)

def Reads (f : X → ℝ) : Prop :=
  ∀ i w, w ∈ closedBall 0 (T.piece i).radius →
    f (T.chart i w) = Real.log (Complex.normSq ((T.piece i).unit w))

theorem values (f : X → ℝ) (hf : T.Reads f) :
    T.test f = ∑ i, Real.log (Complex.normSq (relative p q B i)) := by
  exact Finset.sum_congr rfl fun i _ => (T.piece i).value _ (hf i)

end Disks

theorem read_ratio {X : Type} (h : p.Allowed D E) (j : q.Allowed D E)
    (T : Disks p q D X) (U : Disks p q E X) (f : X → ℝ)
    (ht : T.Reads f) (hu : U.Reads f) :
    T.test f - U.test f = logSq (outgoing h / outgoing j) := by
  rw [log_relative, T.values f ht, U.values f hu]

/-- Subtract the evaluations of the auxiliary section on the two original
divisors. The resulting difference is independent of the auxiliary choice. -/
theorem read_change {X : Type} (h : p.Allowed D E) (j : q.Allowed D E)
    (T : Disks p q D X) (U : Disks p q E X) (f : X → ℝ)
    (ht : T.Reads f) (hu : U.Reads f) :
    T.test f - U.test f - (logSq (incoming h) - logSq (incoming j)) =
      logSq (h.weight / j.weight) := by
  rw [read_ratio h j T U f ht hu, weight, weight, div_div_div_comm,
    logSq_div (outgoing h / outgoing j), logSq_div (incoming h)]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
