import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesPower

/-! The compactly supported difference of exact powers has integral zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary

variable {d : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge

theorem agree_near {K : Set E} {a b : E → Alt d 1}
    (hs : tsupport (a - b) ⊆ K) {x : E} (hx : x ∉ K) : a =ᶠ[𝓝 x] b := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with y hy
  exact sub_eq_zero.mp hy

theorem compact_primitive {K : Set E} (hk : IsCompact K)
    {a b : E → Alt d 1} (hs : tsupport (a - b) ⊆ K) (j : ℕ) :
    HasCompactSupport (primitivePower a j - primitivePower b j) := by
  apply IsCompact.of_isClosed_subset hk (isClosed_tsupport _)
  intro x hx
  by_contra h
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [(agree_near hs h).eventuallyEq_nhds] with y hy
  simp [primitivePower,hy.eq_of_nhds,hy.extDeriv_eq]

theorem power_stokes {K : Set E} (hk : IsCompact K) {a b : E → Alt d 1}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hs : tsupport (a - b) ⊆ K) (j : ℕ) (v : Fin (2 * j) → E) :
    (∫ x, power (extDeriv a x) j v - power (extDeriv b x) j v) = 0 := by
  cases j with
  | zero => simp [power]
  | succ j =>
    let A := primitivePower a j
    let B := primitivePower b j
    have hd : ContDiff ℝ ∞ A := diff_primitivePower ha j
    have he : ContDiff ℝ ∞ B := diff_primitivePower hb j
    have hv (x : E) : extDeriv (A - B) x = extDeriv A x - extDeriv B x := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ B, extDeriv_add
        (hd.differentiable (by simp) x) (show DifferentiableAt ℝ ((-1 : ℝ) • B) x from
          (he.const_smul (-1 : ℝ)).differentiable (by simp) x),
        extDeriv_smul, neg_one_smul, sub_eq_add_neg]
    refine Eq.trans ?_ (integral_compactExtDeriv_eq_zero volume (A - B)
      ((hd.sub he).of_le (by simp)) (compact_primitive hk hs j) v)
    apply integral_congr_ae
    filter_upwards with x
    rw [hv]
    unfold A B
    rw [deriv_primitivePower ha,deriv_primitivePower hb]
    rfl


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
