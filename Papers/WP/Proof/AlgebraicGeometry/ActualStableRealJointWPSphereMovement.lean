import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFour

/-! A fixed smooth motion multiplied by one analytic parameter on every actual four-point chart. -/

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

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable (i : Index (families h₄))
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)

theorem moving_fourth (x : V) (hx : x ∈ smoothOpen h₄ i) :
    let _ := hx.2
    ∃ (a : ℂ) (χ : ContDiffBump a) (t : V → ℂ),
      AnalyticAt ℝ t x ∧ t x = 0 ∧
      (∀ᶠ z in 𝓝 a, χ z = 1) ∧ (∀ᶠ z in 𝓝 (0 : ℂ), χ z = 0) ∧
      (∀ᶠ z in 𝓝 (1 : ℂ), χ z = 0) ∧
      ∀ᶠ y in 𝓝 x, ∃ (_ : Smooth (Y₀ y).prestable.projection)
        (H : Surface h₄ (Y₀ x) ≃ₜ Surface h₄ (Y₀ y)),
        (∀ z, H (loc h₄ (Y₀ x) false z) = loc h₄ (Y₀ y) false (z + χ z • t y)) ∧
        ∀ j, H (marked h₄ j) = marked h₄ j ∧
          ∀ᶠ u in 𝓝 (marked h₄ j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ H u := by
  let _ := hx.2
  obtain ⟨f, hf, h⟩ := moving_label h₄ i x hx (3 : Fin 4) (by decide)
  let a := f (c₀ x)
  have ha : marked h₄ (3 : Fin 4) = loc h₄ (Y₀ x) false a := h.self_of_nhds.choose_spec
  obtain ⟨h0, h1⟩ := fourth (Y₀ x) _ ha
  obtain ⟨χ, h₀, h₁, h₂⟩ := fixed_bump a h0 h1
  let t := fun y => f (c₀ y) - a
  have ht : AnalyticAt ℝ t x :=
    ((hf.restrictScalars (𝕜 := ℝ)).comp ((c₀).analyticAt x)).sub analyticAt_const
  have he : t x = 0 := sub_self _
  refine ⟨a, χ, t, ht, he, h₂, h₀, h₁, ?_⟩
  have ho := ht.continuousAt
  rw [ContinuousAt, he] at ho
  filter_upwards [h, ho.eventually (bump_shift χ)] with y hy hg
  obtain ⟨hs, hm⟩ := hy
  obtain ⟨e, h'⟩ := hg
  refine ⟨hs, move_four (Y₀ x) (Y₀ y) _ (t y) ha ?_ χ h₀ h₁ h₂ e h'⟩
  rw [show a + t y = f (c₀ y) by dsimp [t]; abel]
  exact hm

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
