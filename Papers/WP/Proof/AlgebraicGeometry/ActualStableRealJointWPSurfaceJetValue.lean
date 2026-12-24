import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceJetPair

/-! A frame gives a nowhere-zero analytic one-form on its open domain. -/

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

def value (z : ℂ) : ℂ := Classical.epsilon (Scale D M i z)
variable {D i j} {z : ℂ}

omit [Smooth C.prestable.projection] in
theorem scale_value {c : ℂ} (h : Scale D M i z c) (hz : z ∈ ball 0 D.r)
    (hi : ⊤ ≤ D.point z ⁻¹ᵁ W i) :
    value D i z = c ∧ c ≠ 0 := by
  let _ : IsAffine (W i) := ((M) i).originalOpen_isAffine
  obtain ⟨t, ht⟩ := D.read_tangent (ball_subset_closedBall hz) hi
  have hv : Scale D M i z (value D i z) := Classical.epsilon_spec ⟨c, h⟩
  rw [h t] at ht
  exact ⟨mul_left_cancel₀ (left_ne_zero_of_mul ht) ((hv t).symm.trans (h t)),
    right_ne_zero_of_mul ht⟩

variable (hr : 2 < 2 * g + n)

include hr in
theorem value_scale (hz : z ∈ ball 0 D.r) (hi : ⊤ ≤ D.point z ⁻¹ᵁ W i) :
    Scale D M i z (value D i z) ∧ value D i z ≠ 0 := by
  obtain ⟨c, hc, _⟩ := scale_pair D i i hr hz hi hi
  rw [(scale_value hc hz hi).1]
  exact ⟨hc, (scale_value hc hz hi).2⟩

include hr in
theorem value_ratio (hz : z ∈ ball 0 D.r) (hi : ⊤ ≤ D.point z ⁻¹ᵁ W i)
    (hj : ⊤ ≤ D.point z ⁻¹ᵁ W j) :
    value D j z = D.ratio M i j z * value D i z := by
  obtain ⟨c, hc, hd⟩ := scale_pair D i j hr hz hi hj
  rw [(scale_value hc hz hi).1, (scale_value hd hz hj).1]

include hr in
theorem value_analytic (hz : z ∈ ball 0 D.r) (hi : ⊤ ≤ D.point z ⁻¹ᵁ W i) :
    AnalyticAt ℂ (value D i) z := by
  let _ : IsAffine (W i) := ((M) i).originalOpen_isAffine
  have hc := ball_subset_closedBall hz
  obtain ⟨t, ht⟩ := D.read_tangent hc hi
  have ha := (D.analytic_readOn t hc hi).deriv
  have hb := D.analytic_readOn (jet M i t) hc hi
  have hn := left_ne_zero_of_mul (((value_scale hr hz hi).1 t).symm.trans_ne ht)
  apply (ha.div hb hn).congr
  filter_upwards [D.on_open hc hi, hb.continuousAt.eventually_ne hn,
    isOpen_ball.eventually_mem hz] with y hy h h'
  exact (div_eq_iff h).mpr (((value_scale hr h' hy).1 t).trans (mul_comm _ _))

include hr in
theorem value_transfer {E : Disk C.prestable.projection} {w : ℂ}
    (hz : z ∈ ball 0 D.r) (hw : w ∈ ball 0 E.r) (he : D.point z = E.point w)
    (hu : ⊤ ≤ E.point w ⁻¹ᵁ W i) :
    value D i z = value E i w * deriv (D.transfer E) z :=
  (scale_value ((value_scale hr hw hu).1.move hz hw he hu) hz (he.symm ▸ hu)).1

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
