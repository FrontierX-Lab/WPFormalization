import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceJetValue

/-! The orders of the algebraic differential are the orders in analytic disk coordinates. -/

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
namespace Surface
namespace Genus
open Vertical Deligne.Sections Deligne.Graph

variable {g n : ℕ} {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    (D : Disk C.prestable.projection)
attribute [local instance] Deligne.Adjunction.separated
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" q:max => ActualRelativeCanonicalModuleFrame.originalOpen (M q)

variable (hr : 2 < 2 * g + n) {j : C.prestable.curve}
    (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)

include hr in
theorem normal_expression :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), value D j z = z ^ (Disk.atPoint B (D.point 0)) * u z := by
  obtain ⟨i, u, hi, ha, hn, he⟩ := D.local_expression B
  have h₀ := mem_ball_self (x := (0 : ℂ)) D.pos
  refine ⟨u * value D i, ha.mul (value_analytic hr h₀ hi),
    mul_ne_zero hn (value_scale hr h₀ hi).2, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) D.pos),
    mem_nhdsWithin_of_mem_nhds (D.on_open (mem_closedBall_self D.pos.le) hi)]
      with z hz h hp hv
  rw [value_ratio hr hp hv (hz h).1, (hz h).2, Pieces.Moving.Radial.localSection, Pi.mul_apply,
    mul_assoc]

include hr in
theorem away_frame {z : ℂ} (hz : z ∈ ball 0 D.r)
    (h : ∀ a, D.point z ≠ Disk.places B a) :
    ⊤ ≤ D.point z ⁻¹ᵁ W j := by
  obtain ⟨H, hH⟩ := Patch.exists_at hr (Drop.forget hr) C (Collision.dimension_succ hr)
    (atlas hr) (atlas (Collision.stable_succ hr))
    ⟨D.point z, D.ground_eq (ball_subset_closedBall hz)⟩
  change H.disk.point 0 = D.point z at hH
  let w := D.point z (IsLocalRing.closedPoint ℂ)
  have hw : w ∈ W j := by
    by_contra hx
    obtain ⟨a,ha⟩ := B.point.surjective ⟨w,hx⟩
    apply h a
    rw [← hH]
    apply H.disk.center_eq (B.localExpression a).toParameter
    rw [hH]
    exact (congrArg Subtype.val ha).symm
  intro y _
  rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  exact hw

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
