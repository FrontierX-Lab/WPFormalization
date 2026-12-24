import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRemark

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


theorem some_curve (h : 2 < 2 * g + n) : Nonempty (Physical.Object g n) := by
  induction g generalizing n with
  | zero =>
    let B := complexTrinionStableFamily (𝟙 k₀)
    let _ : Smooth B.prestable.projection := complexTrinionStableFamily_smooth (𝟙 k₀)
    have h₀ : 2 < 2 * 0 + 3 := by decide
    have hn : ((⊤ : B.prestable.curve.Opens) : Set B.prestable.curve).Nonempty := by
      exact ⟨site (marked (C := B) h₀ 0),trivial⟩
    let e := Set.Infinite.natEmbedding _ (open_points (C := B) h₀ hn)
    obtain ⟨Y,_⟩ := remark h B (fun i => (e i.val).val)
      fun i j he => Fin.ext (e.injective (Subtype.ext he))
    exact ⟨Y⟩
  | succ g ih =>
    obtain ⟨Y⟩ := ih (n := n + 2) (by omega)
    exact ⟨Clutch.Loop.join Y⟩

open WP.Geometry.Cohomology StableMarkedFamilyOver PencilGrad PencilSlice

theorem some_rational (h : 2 < 2 * g + n) :
    ∃ i : Charts h, Nonempty (Rational (families h i).ground) := by
  let _ : ∀ i, Smooth (families h i).ground :=
    (PencilSlice.countable_atlas h).choose_spec.choose_spec.2.2.1
  obtain ⟨J,a,_,hZ⟩ := finite_atlas h
  let Z := fun j => families h (a j)
  let _ : ∀ j, LocallyOfFinitePresentation (Z j).ground := fun j =>
    inferInstanceAs (LocallyOfFinitePresentation (families h (a j)).ground)
  have hc := ((atlas_iff_complex_and_etale (Y := Z) h).mp hZ).1
  obtain ⟨Y⟩ := some_curve h
  obtain ⟨j,L,hL⟩ := complex_point h hc Y
  exact ⟨a j,⟨⟨L.right,hL⟩⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
