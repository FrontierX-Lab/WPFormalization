import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSlidingParts
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCorrection

/-! Cutoff-independent localization with distinct moving centers for each zero and pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {ι : Type} [Fintype ι] {C : Cover ι}
    {g n k l a b : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p q : Data x k l} {D : Cut F 3 a} {E : Cut F 2 b}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {T : Tests C V} {Ω : ι → ℂ → ℝ} {s s' t : V}

structure SlidingFormula (T : Tests C V) (Ω : ι → ℂ → ℝ) (p q : Data x k l)
    (D : Cut F 3 a) (E : Cut F 2 b) (s s' t : V) where
  zeroes : Disks p q D (ι × ℂ)
  poles : Disks p q E (ι × ℂ)
  positive : Sliding C zeroes
  negative : Sliding C poles
  adjust : ∀ i, Correction (C.weight i i) (T.value t i) (T.value (s - s') i) (Ω i)
    (positive.density i - negative.density i)
  zero_values : zeroes.Reads (T.eval (s - s'))
  pole_values : poles.Reads (T.eval (s - s'))

def SlidingFormula.localize (U : SlidingFormula T Ω p q D E s s' t)
    (hΩ : ∀ i, Continuous (Ω i)) (hn : ∀ i z, 0 ≤ C.weight i i z) :
    (T.energy hΩ).Localization p q D E s s' t where
  zeroes := U.zeroes
  poles := U.poles
  chartZero := U.zero_values
  chartPole := U.pole_values
  parts := by
    have h := U.adjust
    unfold Correction at h
    choose c hc hd he using h
    exact sliding_parts U.positive U.negative T hΩ hn (s - s') t c hc hd he

theorem SlidingFormula.evaluate (U : SlidingFormula T Ω p q D E s s' t)
    (hΩ : ∀ i, Continuous (Ω i)) (hn : ∀ i z, 0 ≤ C.weight i i z)
    (h : p.Allowed D E) (j : q.Allowed D E) :
    (T.energy hΩ).height s t - (T.energy hΩ).height s' t =
      logSq (outgoing h / outgoing j) :=
  (U.localize hΩ hn).evaluate h j

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
