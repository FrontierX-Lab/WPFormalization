import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceJetMove

/-! Read a pair of canonical frames at a marked or unmarked point. -/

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
    (D : Disk C.prestable.projection) (i j : C.prestable.curve)
attribute [local instance] Deligne.Adjunction.separated
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" q:max => ActualRelativeCanonicalModuleFrame.originalOpen (M q)

theorem scale_zero (hi : ⊤ ≤ D.point 0 ⁻¹ᵁ W i) (hj : ⊤ ≤ D.point 0 ⁻¹ᵁ W j) :
    ∃ c, Scale D M i 0 c ∧ Scale D M j 0 (D.ratio M i j 0 * c) := by
  by_cases ho : ∀ a, D.point 0 ≠ C.prestable.marks a
  · let T := (Fresh.ofPoint C _ (D.ground_eq (mem_closedBall_self D.pos.le)) ho).family
    let A : AtMark T := ⟨D, rfl⟩
    let x := T.prestable.marks 0
    let s := T.prestable.section_eq 0
    exact scale_pointed A (Adjunction.atlas C) i j (Adjunction.pointAdjunction C x s)
      (Adjunction.point_along C x s) hi hj
  push Not at ho
  obtain ⟨a, ha⟩ := ho
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    let T := relabelStableFamily C (Equiv.swap 0 a)
    have he : D.point 0 = T.prestable.marks 0 := by
      change _ = C.prestable.marks (Equiv.swap 0 a 0)
      rw [Equiv.swap_apply_left]
      exact ha
    let A : AtMark T := ⟨D, he⟩
    let x := T.prestable.marks 0
    let s := T.prestable.section_eq 0
    rw [he] at hi hj
    exact scale_pointed A (Adjunction.atlas C) i j (Adjunction.pointAdjunction C x s)
      (Adjunction.point_along C x s) hi hj

theorem scale_pair (hr : 2 < 2 * g + n) {z : ℂ} (hz : z ∈ ball 0 D.r)
    (hi : ⊤ ≤ D.point z ⁻¹ᵁ W i) (hj : ⊤ ≤ D.point z ⁻¹ᵁ W j) :
    ∃ c, Scale D M i z c ∧ Scale D M j z (D.ratio M i j z * c) := by
  obtain ⟨H, hH⟩ := Patch.exists_at hr (Drop.forget hr) C (Collision.dimension_succ hr)
    (atlas hr) (atlas (Collision.stable_succ hr))
    ⟨D.point z, D.ground_eq (ball_subset_closedBall hz)⟩
  change H.disk.point 0 = D.point z at hH
  have h₀ : (0 : ℂ) ∈ ball 0 H.disk.r := mem_ball_self H.disk.pos
  rw [← hH] at hi hj
  obtain ⟨c, ha, hb⟩ := scale_zero H.disk i j hi hj
  refine ⟨_, ha.move hz h₀ hH.symm hi, ?_⟩
  rw [← mul_assoc, D.same_ratio M i j H.disk hH.symm]
  exact hb.move hz h₀ hH.symm hj

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
