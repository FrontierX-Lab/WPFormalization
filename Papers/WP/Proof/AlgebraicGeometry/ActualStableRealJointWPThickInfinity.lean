import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFourthRatio

/-! A sphere automorphism fixing infinity has affine expression in the finite chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
namespace Sphere

variable {m n : ℕ} {h : 2 < 2 * 0 + m} {k : 2 < 2 * 0 + n}
    {C : StableMarkedCurveFamily G₀ 0 m} [Smooth C.prestable.projection]
    {B : StableMarkedCurveFamily G₀ 0 n} [Smooth B.prestable.projection]
    (e : Surface h C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface k B)


variable (he : e (loc h C true 0) = loc k B true 0)

include he in
theorem entire_expression (w : ℂ) :
    loc k B false (expression e false false w) = e (loc h C false w) ∧
      DifferentiableAt ℂ (expression e false false) w := by
  have hn : e (loc h C false w) ≠ loc k B true 0 :=
    (e.injective.ne (loc_ne h C w)).trans_eq he
  exact ⟨expression_at e hn, expression_diff e hn⟩

include he in
theorem at_infinity :
    DifferentiableAt ℂ (expression e true true) 0 ∧ expression e true true 0 = 0 ∧
      deriv (expression e true true) 0 ≠ 0 := by
  have hn : e (loc h C true 0) ≠ loc k B false 0 := he.trans_ne (loc_ne k B 0).symm
  have hi : e.symm (loc k B true 0) ≠ loc h C false 0 :=
    (e.symm_apply_eq.mpr he.symm).trans_ne (loc_ne h C 0).symm
  have hd : DifferentiableAt ℂ (expression e true true) 0 := expression_diff e hn
  have hz : expression e true true 0 = 0 := by rw [expression,he,read_loc]
  have hi' : DifferentiableAt ℂ (expression e.symm true true) (expression e true true 0) := by
    rw [hz]
    exact expression_diff e.symm hi
  have hc : expression e.symm true true ∘ expression e true true =ᶠ[𝓝 0] id := by
    filter_upwards [away_near e (i := true) (j := true) hn] with w hw
    rw [Function.comp_apply,expression,expression_at e hw,
      Diffeomorph.symm_apply_apply,read_loc]
    rfl
  have hm := hc.deriv_eq
  rw [deriv_comp 0 hi' hd,deriv_id] at hm
  exact ⟨hd,hz,right_ne_zero_of_mul (hm.trans_ne one_ne_zero)⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
