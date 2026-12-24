import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedParameter

/-! Location of the moving point in the affine chart of every rational fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere.Universal

variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "C₅" => StableMarkedCurveFamily K₀ 0 (qₙ + 4)
local notation "C₄" => StableMarkedCurveFamily K₀ 0 (qₙ + 3)
local notation "R₀" x:max => retainedCurve h₄ x
open Physical Pieces
open scoped Real

open Physical.Holonomy.Goldman.Periods.Filling.Developing
theorem mark_unlabel (G : C₅) [Smooth G.prestable.projection] :
    let _ : Smooth (retainedCurve h₄ G).prestable.projection :=
      inferInstanceAs (Smooth G.prestable.projection)
    ∃ e : Surface h₅ G ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₄ (retainedCurve h₄ G),
      ∀ p, e p = forgetPoint G p := by
  let _ : Smooth (retainedCurve h₄ G).prestable.projection :=
    inferInstanceAs (Smooth G.prestable.projection)
  obtain ⟨h₁, h₂⟩ := removable_equivalence (unlabel G) ∅ Set.finite_empty
    (fun z _ => forget_analytic G z)
  exact ⟨⟨(unlabel G).toEquiv, h₁, h₂⟩, fun _ => rfl⟩

theorem moves_position {D : C₄} [Smooth D.prestable.projection] {w : Surface h₄ D}
    {u : ℂ} (h : MovesMark (T := D) w.point u) (ho : ∀ j, w ≠ marked h₄ j) :
    u ≠ 0 ∧ w = loc h₄ D false u⁻¹ := by
  obtain ⟨G, hG, a, hu, hw⟩ := h
  let _ : Smooth (retainedCurve h₄ G).prestable.projection := hG
  obtain ⟨k, hk⟩ := mark_unlabel G
  let e := k.trans (analyticTransport h₄ a)
  have hM (j : Fin (qₙ + 3)) : e (marked h₅ j.succ) = marked h₄ j := by
    change analyticTransport h₄ a (k _) = _
    rw [hk]
    exact transport_marked h₄ a j
  have h₁ : e (loc h₅ G false 1) = loc h₄ D false 0 := by
    rw [loc_one, loc_zero]
    exact hM 0
  have h₂ : e (loc h₅ G true 0) = loc h₄ D false 1 := by
    rw [loc_infty, loc_one]
    exact hM 1
  have h₃ : e (loc h₅ G false u) = loc h₄ D true 0 := by
    rw [← hu, loc_infty]
    exact hM 2
  obtain ⟨q, hq⟩ := (loc_range h₄ D false w).mpr (by
    change w ≠ loc h₄ D true 0
    rw [loc_infty]
    exact ho _)
  have hn : q ≠ 0 := by
    intro hq'
    rw [hq', loc_zero] at hq
    exact ho _ hq
  have h₀ : e (loc h₅ G false 0) = loc h₄ D false q := by
    rw [loc_zero, ← hq]
    change analyticTransport h₄ a (k _) = w
    rw [hk]
    exact Surface.ext hw
  have he := cross_ratio e h₃ h₂ h₀ h₁ hn
  rw [zero_sub, zero_sub, neg_div_neg_eq, one_div] at he
  rw [he, inv_inv]
  exact ⟨inv_ne_zero hn, hq⟩

open Physical.Liouville Physical.Holonomy.Goldman.Periods.Filling
variable {t : ℂ → ℂ} {z : ℂ}

theorem read_param {D : C₄} [Smooth D.prestable.projection]
    (U : UniformizesCurves h₄) (A : Disk D.prestable.projection) {a : ℂ → ℂ}
    (hz : t z ∈ ball 0 A.r) (ho : ∀ j, A.point (t z) ≠ D.prestable.marks j)
    (ht : AnalyticAt ℂ t z) (hn : deriv t z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, loc h₄ D false (a w) = parametrization h₄ A (t w)) :
    ReadsArea (develop h₄ U D ∘ loc h₄ D false ∘ a) z
      (hyperbolicLog h₄ U A (t z) + Real.log (Complex.normSq (deriv t z))) := by
  obtain ⟨b, hb⟩ := regular_area (uniformized_disk h₄ (develop h₄ U D) A hz)
    (hyperbolic_ordinary h₄ U A hz ho)
  refine read_reparam (g := develop h₄ U D ∘ parametrization h₄ A) ?_ ht hn ?_
  · exact ⟨b, hb.self_of_nhds.2.2.1, hb.mono fun _ hw => ⟨hw.1.differentiableAt, hw.2.2.2.2⟩⟩
  exact he.mono fun _ hw => congrArg (develop h₄ U D) hw

end Sphere.Universal
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
