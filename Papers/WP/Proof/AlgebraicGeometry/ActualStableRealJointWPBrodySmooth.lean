import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyLiouville

/-! Analytic planes in actual algebraic smooth fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
open Physical.Holonomy.Goldman.Periods.Filling

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection]

open WP.V5.Local.BorderedWP

include hr in
theorem punctured_plane (a : ℂ → Point C.prestable.curve)
    (ha : ∀ z, Brody.Plot a z) (hb : ∀ z, a z ≫ C.prestable.projection = 𝟙 _)
    (ho : ∀ z i, a z ≠ C.prestable.marks i) (z : ℂ) : a z = a 0 := by
  let b : ℂ → Surface hr C := fun w => ⟨a w,hb w⟩
  let U := uniformizes hr
  let D := develop hr U C
  let B := D ∘ b
  have hB (w) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B w :=
    ((D.contMDiff _).of_le (by simp)).comp w (plot_smooth hr C b (ha w))
  have hO (w) : Ordinary _ (B w) := by
    apply (ordinary_iff (U C).choose).mpr
    intro i he
    rw [← develop_mark hr U i] at he
    exact ho w i (congrArg Surface.point (D.injective he))
  have hh := plane_constant _ B hB hO z
  exact congrArg Surface.point (D.injective hh)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface
