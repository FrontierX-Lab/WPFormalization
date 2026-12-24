import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNScalarMetrics

/-! Boundary growth formulated on first and second derivatives of a scalar potential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving ContinuousAlternatingMap
namespace SmoothCurves
local notation "R" => comparisons hr

namespace Scalar
variable {hr} {L : Fin n → ℝ} (P : Scalar hr L)
local notation "C" => complexAtlas hr
local notation "Arr" => Arrow (comparisons hr)

def slope (i : Idx) (x v : V) : ℝ :=
  (4 * Real.pi)⁻¹ * fderiv ℝ (P.value i) x (rotation d₀ v)

def levi (i : Idx) (x u v : V) : ℝ :=
  (4 * Real.pi)⁻¹ *
    (fderiv ℝ (fun y => fderiv ℝ (P.value i) y (rotation d₀ v)) x u -
      fderiv ℝ (fun y => fderiv ℝ (P.value i) y (rotation d₀ u)) x v)

theorem curvature_apply (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) (u v : V) :
    P.metrics.curvature L i x ![u,v] = P.levi i x u v := by
  rw [P.curvature_eq i hx]
  exact dc_two _ (P.smooth i x hx) u v

def Controlled (i : Idx) (p : V) : Prop :=
  ∀ E : Poincare.Coordinates (smoothOpen hr i) p,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
      (∀ v, ‖P.slope i x (E.frame x v)‖ ≤ B * ‖v‖) ∧
      ∀ v w, ‖P.levi i x (E.frame x v) (E.frame x w)‖ ≤ B * (‖v‖ * ‖w‖)

theorem moderate (i : Idx) (p : V) (h : P.Controlled i p) : P.metrics.Moderate L i p := by
  intro E
  obtain ⟨B,hB,hc⟩ := h E
  refine ⟨B,hB,?_⟩
  filter_upwards [hc] with x hx
  intro hu
  obtain ⟨h₁,h₂⟩ := hx hu
  constructor
  · apply ContinuousAlternatingMap.opNorm_le_bound _ hB
    intro v
    rw [compContinuousLinearMap_apply,Fin.prod_univ_two,show E.frame x ∘ v =
      ![E.frame x (v 0),E.frame x (v 1)] by funext j; fin_cases j <;> rfl,
      P.curvature_apply i hu]
    exact h₂ _ _
  · rw [P.connection_eq i hu]
    apply ContinuousAlternatingMap.opNorm_le_bound _ hB
    intro v
    rw [compContinuousLinearMap_apply,Fin.prod_univ_one,dc_apply]
    exact h₁ _

end Scalar
end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
