import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeOfLift

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

theorem lift_meromorphic (hU : IsAffineOpen U) (hu : (U : Set (X)).Nonempty)
    (hm : ∀ y, Mer f y) (ho : ∀ y, site y ∈ U → Hol f y) :
    ∃ s : Γ(X, U), ∀ y : M, site y ∈ U → readSection s y = f y := by
  obtain ⟨a,b,hb,he⟩ := ratio hU hu hm ho
  obtain ⟨s,hs⟩ := clear_denominator hU a b hb f
    (fun y hy => (ho y (in_open.mpr hy)).continuousAt)
    (fun y hy => he y (in_open.mpr hy))
  exact ⟨s,fun y hy => hs y (in_open.mp hy)⟩

theorem algebraic_maps (hr : 2 < 2 * g + n) : AlgebraicMaps hr := by
  apply of_lift hr
  intro Y Z _ _ F hF hfin V W hV _ hv h t
  obtain ⟨p,hp⟩ := (open_points hr hv).nonempty
  have hw : (W : Set Z.prestable.curve).Nonempty := ⟨_,h p hp⟩
  exact lift_meromorphic hV hv (mer_pull F hF hfin hw t) fun y hy =>
    (hol_section t (h y hy)).comp y ((hF y).of_le (by simp))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
