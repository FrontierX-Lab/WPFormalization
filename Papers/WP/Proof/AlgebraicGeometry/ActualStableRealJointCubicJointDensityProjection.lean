import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCommon

/-! The measured cut projects the full curvature density to the actual WP measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Holonomy

namespace Drop.MeasuredCut

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "W₁" => FiniteCover.tracePartition (arrows hr) (cover hr)
local notation "hr₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "F₁" => actualWPStableFN g (n + 1) hr₁ 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) hr₁ 0 (fun _ => le_rfl)
local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "C" => Fin (Exists.choose (finite hr))

def projectedDensity (f : BorderedWP.Moduli (P₁) 0 → ℝ) (l : C) (y : V) :=
  f (K.projection ((W₁).chart l) y) *
    ((W₁).weight l y * liouville (K.N.metrics.curvature 0 ((W₁).chart l) y))

theorem projection_integral (hN : GoodPotential hr₁ K.N)
    {f : BorderedWP.Moduli (P₁) 0 → ℝ} (hf : Integrable f (ν₁)) :
    (∀ l, Integrable (K.projectedDensity f l)) ∧
    (∫ x, f x ∂(ν₁)) = ∑ l, ∫ y, K.projectedDensity f l y := by
  have hα : ∀ i, ∀ x ∈ smoothOpen hr₁ i, 0 ≤ liouville (K.N.metrics.curvature 0 i x) :=
    fun i x hx => Surface.semipositive_liouville hr₁ K.N i hx (hN.1 i x hx)
  let _ := actual_marking_countable hr₁
  have hv := K.J.chart_integral hr₁ (sectionFN (F₁) K.waist) K.O (fullCover hr) K.N.metrics
    K.height (regular_packet (hr := hr₁) _ _ _ _ K.cuffs hα)
    (critical_free (hr := hr₁) _ _ _ _ K.cuffs hα) hf
  dsimp only at hv
  simp_rw [full_weight] at hv
  exact hv

end Drop.MeasuredCut

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
