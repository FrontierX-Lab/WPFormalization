import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTargetSectionMap

/-! A nonzero denominator may be canceled against continuous functions on the affine open. -/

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

variable {U : C.prestable.curve.Opens} (hU : IsAffineOpen U)
set_option quotPrecheck false
local notation "R" => Γ(C.prestable.curve,U)

include hU in
omit [Smooth C.prestable.projection] in
theorem read_ne_zero (b : R) {x : Surface hr C} (hx : site x ∈ (X).basicOpen b) :
    site x ∈ U ∧ readSection b x ≠ 0 := by
  have hu := (X).basicOpen_le b hx
  refine ⟨hu,?_⟩
  have h := in_open.mp hu
  let t := affineTargetSectionMap x.point (eq_top_iff.mpr h)
  have he : Spec.map t ≫ hU.fromSpec = x.point := specMap_affineTargetSectionMap _ _ hU
  have ht : Spec.map t (o) ∈ hU.fromSpec ⁻¹ᵁ (X).basicOpen b := by
    change (Spec.map t ≫ hU.fromSpec) (o) ∈ (X).basicOpen b
    rwa [he]
  rw [hU.fromSpec_preimage_basicOpen] at ht
  change t b ∉ (o).asIdeal at ht
  rw [show (o).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot] at ht
  rw [readSection,dite_eq_left h]
  exact ht

theorem denominator_open (b : R) (hb : b ≠ 0) :
    ((X).basicOpen b : Set (X)).Nonempty := by
  let _ := Moving.integral C
  exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp
    (hb ∘ (AlgebraicGeometry.basicOpen_eq_bot_iff b).mp)

include hU in
theorem cancel_continuous (b : R) (hb : b ≠ 0)
    {f t : Surface hr C → ℂ} (h : ∀ y, ⊤ ≤ y.point ⁻¹ᵁ U →
      readSection b y * f y = readSection b y * t y)
    {x : Surface hr C} (hf : ContinuousAt f x) (ht : ContinuousAt t x) : f x = t x := by
  let _ := Surface.connected hr C
  obtain ⟨y,_,hy⟩ := component_nonsingleton x
  let _ : Nontrivial (Surface hr C) := ⟨y,x,hy⟩
  by_contra he
  apply infinite_of_mem_nhds x _ (exceptional hr (denominator_open b hb))
  filter_upwards [(hf.sub ht).eventually_ne (sub_ne_zero.mpr he)] with z hz hu
  obtain ⟨hw,hn⟩ := read_ne_zero hU b hu
  exact hz (sub_eq_zero.mpr (mul_left_cancel₀ hn (h z (in_open.mp hw))))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
