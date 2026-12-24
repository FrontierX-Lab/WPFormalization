import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedCancel

/-! Compute a period by any compact weight partitioning the translates of the line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
namespace Weighted

variable {G : Type} [Group G] {D : Set ℂ} {δ : G → ℂ → ℂ}


theorem period_tsum {T : ℝ} (ht : 0 < T) (f : ℝ → ℝ) (hi : Integrable f) :
    (∫ t, f t) = ∑' i : ℤ, ∫ t in Ioc (0 : ℝ) T, f (t + i • T) := by
  let m := fun i : ℤ => (⟨-(i • T),⟨-i,neg_smul _ _⟩⟩ : AddSubgroup.zmultiples T)
  have h₁ : Function.Injective m := by
    intro i j h
    have hx : -(i • T) = -(j • T) := congrArg Subtype.val h
    rw [neg_inj,zsmul_eq_mul,zsmul_eq_mul] at hx
    exact_mod_cast mul_right_cancel₀ ht.ne' hx
  have h₂ : Surjective m := by
    rintro ⟨y,i,rfl⟩
    exact ⟨-i,Subtype.ext (by simp [m])⟩
  let e := Equiv.ofBijective m ⟨h₁,h₂⟩
  rw [(isAddFundamentalDomain_Ioc ht 0 volume).integral_eq_tsum' f hi,← e.tsum_eq]
  simp only [zero_add]
  apply tsum_congr
  intro i
  change (∫ t in Ioc (0 : ℝ) T, f (-(-(i • T)) + t)) = _
  simp [add_comm]

theorem period_value {T c : ℝ} (ht : 0 < T) {f k w : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (k t) t) (hc : Continuous k)
    (he : ∀ t, f (t + T) = f t + c)
    (hw : Continuous w) (hk : HasCompactSupport w)
    (S : Finset ℤ) (hs : ∀ t ∈ Ioc (0 : ℝ) T,
      (∑ i ∈ S, w (t + i • T)) = 1 ∧ ∀ i ∉ S, w (t + i • T) = 0) :
    (∫ t, w t * k t) = c := by
  have hp : Periodic k T := by
    intro t
    have h₁ := (hf (t + T)).comp t ((hasDerivAt_id' t).add_const T)
    have h₂ := (hf t).add_const c
    have h₃ : HasDerivAt (fun s => f s + c) (k (t + T)) t := by
      simpa only [comp_def,he,mul_one] using h₁
    exact h₃.unique h₂
  have hi : Integrable (fun t => w t * k t) :=
    (hw.mul hc).integrable_of_hasCompactSupport (hk.mul_right)
  have hz (i : ℤ) (h : i ∉ S) : (∫ t in Ioc (0 : ℝ) T, w (t + i • T) * k (t + i • T)) = 0 := by
    have h₀ : EqOn (fun t => w (t + i • T) * k (t + i • T))
        (fun _ => (0 : ℝ)) (Ioc (0 : ℝ) T) := fun t ht => by simp only [(hs t ht).2 i h,zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc h₀,integral_zero]
  rw [period_tsum ht _ hi,tsum_eq_sum hz]
  have hh (i : ℤ) (_ : i ∈ S) :
      IntegrableOn (fun t => w (t + i • T) * k (t + i • T)) (Ioc (0 : ℝ) T) :=
    ((hw.mul hc).comp (continuous_id'.add continuous_const)).integrableOn_Ioc
  rw [← integral_finsetSum S hh]
  have hu : EqOn (fun t => ∑ i ∈ S, w (t + i • T) * k (t + i • T)) k (Ioc (0 : ℝ) T) := by
    intro t ht'
    simp only [fun i : ℤ => hp.zsmul i t,← Finset.sum_mul,(hs t ht').1,one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc hu,← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
      (hc.intervalIntegrable _ _)]
  simpa using sub_eq_iff_eq_add.mpr ((he 0).trans (add_comm _ _))

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
