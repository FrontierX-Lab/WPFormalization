import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneConnection

/-! A divisor in a finite system of charts, with signed zeros and poles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
namespace FibreIntegral
namespace Plane


variable {ι : Type} [Fintype ι]


open WP.Geometry.Cohomology WP.External.TopPairing
variable {I A : Type} {d : ℕ} {C : Cover ι}
    {S : OpenSmoothChartArrows I A (RealModel d)}


namespace Parametrization

variable (P : Parametrization C S)


open Radial
variable {L : OpenComplexLineFrames S}


/-- A chart containing a zero or pole is centred there. The closed inner disk
is contained in the plateau of its cutoff and misses other charts' supports. -/
structure Divisor (P : Parametrization C S) (L : OpenComplexLineFrames S) where
  order : ι → ℤ
  radius : ι → ℝ
  pos : ∀ i, 0 < radius i
  unit : ι → ℂ → ℂ
  smooth : ∀ i, ContDiff ℝ ∞ (unit i)
  live : ∀ i z, unit i z ≠ 0
  full : ∀ i, order i ≠ 0 → ∀ z, ‖z‖ ≤ radius i → C.weight i i z = 1
  self : ∀ i z, z ∈ (C.change i i).source → (C.change i i : ℂ → ℂ) =ᶠ[𝓝 z] id
  away : ∀ i j z, i ≠ j → z ∈ (C.change i j).source →
    (order i ≠ 0 → radius i < ‖z‖) ∧
    (order j ≠ 0 → radius j < ‖C.change i j z‖)
  move : ∀ i j z, i ≠ j → z ∈ (C.change i j).source →
    ∃ a : A, S.source a = P.index i ∧ S.target a = P.index j ∧
      P.param i z ∈ S.overlap a ∧
      S.arrow a ∘ P.param i =ᶠ[𝓝 z] P.param j ∘ C.change i j ∧
      (fun w => L.changeFrame a (P.param i w) * localSection (unit i) (order i) w)
        =ᶠ[𝓝 z] localSection (unit j) (order j) ∘ C.change i j

theorem gauge_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    complexLineGaugeForm f z = complexLineGaugeForm g z := by
  unfold complexLineGaugeForm
  rw [h.fderiv_eq,h.eq_of_nhds]

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
