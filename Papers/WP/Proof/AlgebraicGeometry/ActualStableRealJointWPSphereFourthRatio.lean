import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSpherePole

/-! Read the fourth affine coordinate from the three finite labels and infinity. -/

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

variable {t c : ℂ} (ht : e (loc h C false t) = loc k B true 0)
    (hc : e (loc h C true 0) = loc k B false c)

include hc in
theorem removed_limit (t : ℂ) :
    Tendsto (removePole e t c) (cocompact ℂ) (𝓝 (dslope (expression e true false) 0 0)) := by
  let g := expression e true false
  have hg : DifferentiableAt ℂ g 0 :=
    expression_diff e (hc.trans_ne (loc_ne k B c))
  have hg₀ : g 0 = c := by simp only [g, expression, hc, read_loc]
  have hl := (continuousAt_dslope_same.mpr hg).tendsto
  rw [← Metric.cobounded_eq_cocompact]
  have hi : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hh := ((tendsto_const_nhds (x := (1 : ℂ))).sub (hi.const_mul t)).mul (hl.comp hi)
  rw [mul_zero, sub_zero, one_mul] at hh
  apply hh.congr'
  have ht : ∀ᶠ z in Bornology.cobounded ℂ, z ≠ t := by
    rw [Metric.cobounded_eq_cocompact]
    exact (isCompact_singleton (x := t)).compl_mem_cocompact
  filter_upwards [ht, tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z hz hi'
  have hn : z⁻¹ ≠ 0 := hi'
  have hn' : z ≠ 0 := fun h' => hn (by rw [h', inv_zero])
  have he : g z⁻¹ = expression e false false z := by
    simp only [g, expression, reciprocal h C hn']
  rw [Function.comp_apply, dslope_of_ne g hn, slope_def_field, he, hg₀, removePole,
    ite_eq_right hz, sub_zero, div_eq_mul_inv, inv_inv]
  field_simp

include ht hc in
theorem cross_ratio {a b : ℂ} (ha : e (loc h C false 0) = loc k B false a)
    (hb : e (loc h C false 1) = loc k B false b) (hne : a ≠ b) :
    t = (b - c) / (b - a) := by
  have h₀ : 0 ≠ t := fun he => loc_ne k B a (ha.symm.trans (he.symm ▸ ht))
  have h₁ : 1 ≠ t := fun he => loc_ne k B b (hb.symm.trans (he.symm ▸ ht))
  have hd := pole_diff e ht c
  have he := (hd.apply_eq_of_tendsto_cocompact 0 (removed_limit e hc t)).trans
    (hd.apply_eq_of_tendsto_cocompact 1 (removed_limit e hc t)).symm
  rw [removePole, ite_eq_right h₀, removePole, ite_eq_right h₁, expression, expression,
    ha, hb, read_loc, read_loc] at he
  rw [eq_div_iff (sub_ne_zero.mpr hne.symm)]
  linear_combination he

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
