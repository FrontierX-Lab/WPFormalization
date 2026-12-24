import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeInhabited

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


open WP.Geometry.Cohomology StableMarkedFamilyOver

theorem _root_.WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.some_smooth
    (h : 2 < 2 * g + n) : ∃ Y : Physical.Object g n, Smooth Y.prestable.projection := by
  obtain ⟨i,⟨z⟩⟩ := some_rational h
  obtain ⟨U,_,hs,hu⟩ := smooth_approximation h i
  obtain ⟨a,ha,_⟩ := hu z
  let B := (families h i).family
  let p := B.prestable.projection
  have hm : Set.range (a 0).val ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y o]
    exact ha 0
  let w := IsOpenImmersion.lift U.ι (a 0).val hm
  refine ⟨cartesianStableFamily B (w ≫ U.ι),?_⟩
  let e := iteratedPullbackIso p U.ι w
  let _ : Smooth (pullback.snd p U.ι) := hs
  have H : Smooth (e.inv ≫ pullback.snd (pullback.snd p U.ι) w) := inferInstance
  rw [← iteratedPullbackIso_snd p U.ι w,e.inv_hom_id_assoc] at H
  exact H

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
