import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMeasuredCodes

/-! The orbit chart is determined by a measured FN placement and its geometric marking action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements






open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {D : E → Description}
    {w : S.Words} {pr : ℝ × ℝ → E}

/-- A placement is an adapted parent parametrization and, on each positive fibre,
a change of variables from the child markings and physical twists. -/
structure Placement (S : Fixed) (μ : Measure E) (D : E → Description)
    (w : S.Words) (pr : ℝ × ℝ → E) where
  C : Type
  [meas : MeasurableSpace C]
  ρ : Measure C
  [finite : SFinite ρ]
  p : E × C → S.X
  chart : MeasurePreserving p (μ.prod ρ) S.μ
  right : ∀ᵐ t ∂μ, ∀ᵐ c ∂ρ, pr (readWords (S := S) (p (t,c)) w) = t
  pieces : ∀ᵐ t ∂μ, ∃ (m r : ℕ) (Z : Fin m → Fixed) (x : PositiveLengths r),
    D t = labelsOf Z x ∧ ∃ f : twists Z r → C, MeasurePreserving f (input Z r) ρ ∧
      Nonempty (Cutting (S := S) (MulAction.stabilizer S.G w) Z x (fun u => p (t,f u)))

attribute [instance] Placement.meas Placement.finite

namespace Placement
variable (A : Placement S μ D w pr) (hp : Measurable pr)
    (ha : Actual (S := S) (MulAction.stabilizer S.G w))

include ha in
theorem fibre : ∀ᵐ t ∂μ, Fibre (S := S) (MulAction.stabilizer S.G w) (D t)
    (A.ρ.map (fun c => A.p (t,c))) := by
  filter_upwards [A.pieces] with t ht
  obtain ⟨m,r,Z,x,hx,f,hf,⟨K⟩⟩ := ht
  rw [hx]
  apply K.fibre ha
  have h : Measurable (fun c => A.p (t,c)) := A.chart.measurable.comp measurable_prodMk_left
  exact (show MeasurePreserving (fun c => A.p (t,c)) A.ρ _ from ⟨h,rfl⟩).comp hf

def cut (A : Placement S μ D w pr) (hp : Measurable pr)
    (ha : Actual (S := S) (MulAction.stabilizer S.G w)) : Cut S μ D where
  H := MulAction.stabilizer S.G w
  read y := pr (readWords (S := S) y w)
  measurable := hp.comp (read_measurable w)
  invariant a y := congrArg pr (read_fixed w a y)
  C := A.C
  ρ := A.ρ
  p := A.p
  chart := A.chart
  right := A.right
  fibre := A.fibre ha

theorem seed (v : E → ℝ × ℝ)
    (hv : ∀ y : S.X, v (pr (readWords (S := S) y w)) = readWords (S := S) y w) :
    (Occupation.chart (A.cut hp ha)).Seed w v := ⟨rfl,hv⟩

end Placement

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
