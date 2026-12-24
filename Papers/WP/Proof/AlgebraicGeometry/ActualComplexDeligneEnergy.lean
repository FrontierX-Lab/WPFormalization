import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRadialValues

/-! Symmetric fibre energies and localization on an auxiliary split divisor. -/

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

open scoped RealInnerProductSpace Real

/-- Smooth potentials evaluated on the fibre, integrated against the Chern form,
and differentiated in the real Hilbert space of square-integrable gradients. -/
structure Energy (X V H : Type) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  value : V →ₗ[ℝ] X → ℝ
  mean : V →ₗ[ℝ] ℝ
  gradient : V →ₗ[ℝ] H

namespace Energy

variable {X V H : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (I : Energy X V H)

/-- Pairing against the regularized divisor using integration by parts. -/
def test (t : V) : V →ₗ[ℝ] ℝ :=
  I.mean - (4 * π)⁻¹ • (innerₗ H (I.gradient t)).comp I.gradient

def height (s t : V) : ℝ := I.mean t + I.test t s

theorem symmetry (s t : V) : I.height s t = I.height t s := by
  change I.mean t + (I.mean s - (4 * π)⁻¹ * ⟪I.gradient t, I.gradient s⟫) =
    I.mean s + (I.mean t - (4 * π)⁻¹ * ⟪I.gradient s, I.gradient t⟫)
  rw [real_inner_comm]
  ring

theorem difference (s s' t : V) : I.height s t - I.height s' t = I.test t (s - s') := by
  rw [height, height, add_sub_add_left_eq_sub, map_sub]

/-- Localization uses the difference of the two potentials on disks about the auxiliary
zeroes and poles. The auxiliary divisor itself need not be represented on the full atlas. -/
structure Localization (p q : Data x k l) (D : Cut F 3 u) (E : Cut F 2 v)
    (s s' t : V) where
  zeroes : Disks p q D X
  poles : Disks p q E X
  chartZero : zeroes.Reads (I.value (s - s'))
  chartPole : poles.Reads (I.value (s - s'))
  parts : I.test t (s - s') =
    zeroes.test (I.value (s - s')) - poles.test (I.value (s - s'))

variable {I} {s s' t : V}

theorem Localization.evaluate (L : I.Localization p q D E s s' t)
    (h : p.Allowed D E) (j : q.Allowed D E) :
    I.height s t - I.height s' t = logSq (outgoing h / outgoing j) := by
  rw [difference, L.parts]
  exact read_ratio h j L.zeroes L.poles _ L.chartZero L.chartPole

/-- Scalar logarithmic norm of a moving determinant symbol. -/
def potential (I : Energy X V H) (h : p.Allowed D E) (s t : V) :=
  I.height s t - logSq (incoming h)

theorem Localization.exchange (L : I.Localization p q D E s s' t)
    (h : p.Allowed D E) (j : q.Allowed D E) :
    I.potential h s t - I.potential j s' t = logSq (h.weight / j.weight) := by
  rw [potential, potential, sub_sub_sub_comm, difference, L.parts]
  exact read_change h j L.zeroes L.poles _ L.chartZero L.chartPole

end Energy

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
