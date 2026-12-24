import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereProjection

/-! Removal of the unique affine pole by the inverse chart derivative. -/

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

def removePole (t c w : ℂ) :=
  if w = t then dslope (expression e.symm true false) 0 0
  else (w - t) * (expression e false false w - c)

include ht

theorem pole_chart :
    ∀ᶠ z in 𝓝 t, removePole e t c z =
      dslope (expression e.symm true false) 0 (expression e false true z) - (z - t) * c := by
  have hn : e (loc h C false t) ≠ loc k B (!true) 0 := by
    rw [ht]
    exact (loc_ne k B 0).symm
  filter_upwards [away_near e hn] with z hz
  let u := expression e false true z
  have he : loc k B true u = e (loc h C false z) := expression_at e hz
  unfold removePole
  by_cases hzt : z = t
  · subst z
    rw [ite_eq_left rfl, sub_self, zero_mul, sub_zero, expression, ht, read_loc]
  have hu : u ≠ 0 := by
    intro h₀
    rw [h₀, ← ht] at he
    exact hzt (loc_injective h C false (e.injective he.symm))
  have hi : expression e.symm true false u = z := by
    rw [expression, he, e.symm_apply_apply, read_loc]
  have hj : expression e.symm true false 0 = t := by
    rw [expression, ← ht, e.symm_apply_apply, read_loc]
  have hg : expression e false false z = u⁻¹ := by
    have hm := reciprocal k B (inv_ne_zero hu)
    rw [inv_inv] at hm
    rw [expression, ← he, hm, read_loc]
  rw [ite_eq_right hzt, hg, dslope_of_ne _ hu, slope_def_field, hi, hj, sub_zero,
    div_eq_mul_inv, mul_sub]

theorem pole_diff (c : ℂ) : Differentiable ℂ (removePole e t c) := by
  intro z
  by_cases he : z = t
  · subst z
    have h₀ : e.symm (loc k B true 0) ≠ loc h C (!false) 0 := by
      rw [← ht, e.symm_apply_apply]
      exact loc_ne h C t
    let f := expression e.symm true false
    have hd : DifferentiableAt ℂ (dslope f 0) 0 := by
      have hm := away_near e.symm h₀
      apply DifferentiableOn.differentiableAt _ hm
      exact (Complex.differentiableOn_dslope hm).mpr fun w hw =>
        (expression_diff e.symm hw).differentiableWithinAt
    have hn : e (loc h C false t) ≠ loc k B (!true) 0 := by
      rw [ht]
      exact (loc_ne k B 0).symm
    have hd' : DifferentiableAt ℂ (dslope f 0) (expression e false true t) := by
      rwa [expression, ht, read_loc]
    apply DifferentiableAt.congr_of_eventuallyEq _ (pole_chart e ht)
    exact (hd'.comp t (expression_diff e hn)).sub
      ((differentiableAt_id.sub_const _).mul_const c)
  have hn : e (loc h C false z) ≠ loc k B (!false) 0 :=
    fun hz => he (loc_injective h C false (e.injective (hz.trans ht.symm)))
  apply ((differentiableAt_id.sub_const t).mul
    ((expression_diff e hn).sub_const c)).congr_of_eventuallyEq
  exact (eventually_ne_nhds he).mono fun _ hw => ite_eq_right hw

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
