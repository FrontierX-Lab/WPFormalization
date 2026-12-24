import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFourthRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickExpression

/-! Two linear factors for a trinion map. -/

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



theorem fraction :
    ∃ a b c d : ℂ, ∀ z : ℂ, e (loc h C false z) ≠ loc k B true 0 →
      c * z + d ≠ 0 ∧ expression e false false z * (c * z + d) = a * z + b := by
  let f := expression e false false
  rcases cover k B (e (loc h C true 0)) with ⟨a,ha⟩ | ha
  · obtain ⟨t,ht⟩ := (loc_range h C false (e.symm (loc k B true 0))).mpr (by
      intro hi
      have hj : loc k B true 0 = e (loc h C true 0) := e.symm_apply_eq.mp hi
      exact loc_ne k B a (ha.symm.trans hj.symm))
    have ht' : e (loc h C false t) = loc k B true 0 := (e.symm_apply_eq.mp ht).symm
    refine ⟨a,dslope (expression e true false) 0 0 - a * t,1,-t,?_⟩
    intro z hz
    have hn : z ≠ t := fun h' => hz (h'.symm ▸ ht')
    have h₁ := (pole_diff e ht' a).apply_eq_of_tendsto_cocompact z (removed_limit e ha t)
    rw [removePole,ite_eq_right hn] at h₁
    rw [one_mul,← sub_eq_add_neg]
    exact ⟨sub_ne_zero.mpr hn,by linear_combination h₁⟩
  · refine ⟨dslope f 0 0,f 0,0,1,?_⟩
    intro z _
    have hd : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (c := 0) univ_mem).mpr
        (show Differentiable ℂ f from fun y => (entire_expression e ha y).2).differentiableOn)
    have hh : dslope f 0 z = dslope f 0 0 :=
      (hd.apply_eq_of_tendsto_cocompact z (slope_limit e ha)).trans
        (hd.apply_eq_of_tendsto_cocompact 0 (slope_limit e ha)).symm
    have hv := sub_smul_dslope f 0 z
    rw [hh,smul_eq_mul] at hv
    rw [zero_mul,zero_add,mul_one]
    refine ⟨one_ne_zero,?_⟩
    change f z = _
    linear_combination -hv

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
