import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReturnSquare

/-! Bounded returns projecting into one annulus have commuting monodromy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)


open Drop.Thin

theorem commute_annular (a b : Γ) (p q : ℝ → ℍ) (hp : Continuous p) (hq : Continuous q)
    (he : p 0 = q 0) (ha : p 1 = a • p 0) (hb : q 1 = b • q 0)
    {r : ℝ} {d : ℂ} (hr : 0 < r) (G : ℂ → FilledPoint Γ)
    (hg : ∀ z ∈ ringSet r d, z ≠ 0 → ContinuousAt G z ∧ G z ∈ range (oldPoint Γ))
    (f g : ℝ → ℂ) (hf : Continuous f) (hg' : Continuous g)
    (h₀ : f 0 = g 0) (hf₁ : f 1 = f 0) (hg₁ : g 1 = g 0)
    (hfp : ∀ s, f s ∈ ringSet r d ∧ f s ≠ 0 ∧ G (f s) = oldPoint Γ (π₀ (p s)))
    (hgq : ∀ s, g s ∈ ringSet r d ∧ g s ≠ 0 ∧ G (g s) = oldPoint Γ (π₀ (q s))) :
    Commute a b := by
  have hne := (hfp 0).2.1
  have ht : ‖d‖ / r ≤ r := by
    rw [div_le_iff₀ hr]
    exact (hfp 0).1.2.trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp (hfp 0).1.1) hr.le)
  let u (x : ℝ × ℝ) := f x.1 * g x.2 / f 0
  have hu : Continuous u := ((hf.comp continuous_fst).mul (hg'.comp continuous_snd)).div_const _
  have hv (x) : u x ≠ 0 := div_ne_zero (mul_ne_zero (hfp _).2.1 (hgq _).2.1) hne
  have hw (x) := confine_mem hr ht (hv x)
  refine commute_square Γ a b p q hp hq he ha hb (G ∘ (confine r d ∘ u)) ?_ ?_ ?_ ?_ ?_ ?_
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hg _ (hw x).1 (hw x).2).1.comp (f := confine r d ∘ u)
      ((confine_continuous r d (hv x)).comp hu.continuousAt)
  · exact fun x => (hg _ (hw x).1 (hw x).2).2
  · intro s
    change G (confine r d (f s * g 0 / f 0)) = _
    rw [← h₀,mul_div_cancel_right₀ _ hne,confine_eq hr (hfp s).1 (hfp s).2.1]
    exact (hfp s).2.2
  · intro s
    change G (confine r d (f 0 * g s / f 0)) = _
    rw [mul_comm,mul_div_cancel_right₀ _ hne,confine_eq hr (hgq s).1 (hgq s).2.1]
    exact (hgq s).2.2
  · intro s
    simp only [Function.comp_apply,u,hg₁]
  intro s
  simp only [Function.comp_apply,u,hf₁]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
