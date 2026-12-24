import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickInfinity

/-! An explicit change of normalization for two fixed endpoints. -/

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
theorem slope_limit :
    Tendsto (dslope (expression e false false) 0) (cocompact ℂ)
      (𝓝 (deriv (expression e true true) 0)⁻¹) := by
  let f := expression e false false
  let g := expression e true true
  obtain ⟨hd,hz,hn⟩ := at_infinity e he
  have hl : Tendsto (dslope g 0) (𝓝 0) (𝓝 (deriv g 0)) := by
    simpa only [dslope_same] using (continuousAt_dslope_same.mpr hd).tendsto
  rw [← Metric.cobounded_eq_cocompact]
  have hi : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hc := ((hl.comp hi).inv₀ hn).sub (hi.const_mul (f 0))
  rw [mul_zero,sub_zero] at hc
  apply hc.congr'
  have ht : ∀ᶠ z in Bornology.cobounded ℂ, f z ≠ 0 := by
    have hfix : Function.Injective f := by
      intro x y hxy
      exact loc_injective h C false (e.injective ((entire_expression e he x).1.symm.trans
        ((congrArg (loc k B false) hxy).trans (entire_expression e he y).1)))
    rw [Metric.cobounded_eq_cocompact]
    exact (Set.finite_singleton (0 : ℂ) |>.preimage hfix.injOn).isCompact.compl_mem_cocompact
  filter_upwards [ht,tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z hz' hi'
  have hn' : z⁻¹ ≠ 0 := hi'
  have h₁ : z ≠ 0 := fun h' => hn' (by rw [h',inv_zero])
  have hm : g z⁻¹ = (f z)⁻¹ := by
    change read k B true (e (loc h C true z⁻¹)) = _
    rw [reciprocal h C h₁,← (entire_expression e he z).1,← reciprocal k B hz',read_loc]
  change (dslope g 0 z⁻¹)⁻¹ - f 0 * z⁻¹ = dslope f 0 z
  rw [dslope_of_ne g hn',dslope_of_ne f h₁,slope_def_field,slope_def_field,hm,
    show g 0 = 0 from hz,sub_zero,sub_zero,sub_zero,inv_div,div_inv_eq_mul,
    div_eq_mul_inv,sub_mul,mul_comm]

include he in
theorem trinion_expression {x : ℂ} (hx : x ≠ 0)
    (h₀ : e (loc h C false 0) = loc k B false 1)
    (hx' : e (loc h C false x) = loc k B false 0) (w : ℂ) :
    e (loc h C false w) = loc k B false (1 - w / x) := by
  let f := expression e false false
  have hd : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (c := 0) univ_mem).mpr
      (show Differentiable ℂ f from fun y => (entire_expression e he y).2).differentiableOn)
  have hh : dslope f 0 w = dslope f 0 x :=
    (hd.apply_eq_of_tendsto_cocompact w (slope_limit e he)).trans
      (hd.apply_eq_of_tendsto_cocompact x (slope_limit e he)).symm
  have hf := sub_smul_dslope f 0 w
  have hf₀ : f 0 = 1 := by unfold f; rw [expression,h₀,read_loc]
  have hf₁ : f x = 0 := by unfold f; rw [expression,hx',read_loc]
  rw [hh,dslope_of_ne f hx,slope_def_field,hf₀,hf₁,smul_eq_mul] at hf
  rw [← (entire_expression e he w).1]
  apply congrArg (loc k B false)
  change f w = _
  rw [div_eq_mul_inv] at hf ⊢
  linear_combination -hf

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
