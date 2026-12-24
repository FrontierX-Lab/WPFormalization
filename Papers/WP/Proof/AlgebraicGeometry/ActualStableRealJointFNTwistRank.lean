import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLeviOrientation

/-! Twist fields and positivity imply full rank of the parameter map. -/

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

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving
namespace SmoothCurves
local notation "R" => comparisons hr


theorem dual_lengths {d : ℕ} (f : Module.Dual ℝ (RealModel d))
    (h : ∀ i, f (twist i) = 0) (x : RealModel d) :
    f x = ∑ i : Fin d, x (ordered d (.inl i)) * f (frame (ordered d) (.inl i)) := by
  let b := Pi.basisFun ℝ (Fin (2 * d))
  have he := congrArg f (b.sum_repr x)
  simp only [b,map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] at he
  rw [← he,← (ordered d).sum_comp _,Fintype.sum_sum_type]
  simp only [← frame_apply,← show ∀ i : Fin d, twist i = frame (ordered d) (.inr i) from
    fun _ => rfl,h,mul_zero,Finset.sum_const_zero,add_zero]

theorem twist_rank (α : Alt d₀ 2) (A : V →ₗ[ℝ] V)
    (hp : ∀ v, v ≠ 0 → 0 < α ![v, rotation d₀ v])
    (T : Fin d₀ → V) (s : Fin d₀ → ℝ) (hs : ∀ i, s i * s i = 1)
    (ht : ∀ i, A (T i) = twist i)
    (hc : ∀ i u, α ![u, T i] = s i * (split g n (A u)).1 i) :
    Function.Surjective A := by
  rw [← LinearMap.dualMap_injective_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  have ha (u : V) : f (A u) = 0 := DFunLike.congr_fun hf u
  have h (i : Fin d₀) : f (twist i) = 0 := by rw [← ht,ha]
  let k := fun i : Fin d₀ => f (frame (ordered d₀) (.inl i)) * s i
  let w := ∑ i, k i • T i
  have hw (u : V) : α ![u,w] = 0 := by
    change bilinear α u (∑ i, k i • T i) = 0
    rw [map_sum,← ha u,dual_lengths f h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,show bilinear α u (T i) = _ from hc i u,split_length]
    dsimp [k]
    rw [mul_assoc,← mul_assoc (s i),hs,one_mul,mul_comm]
  have hw' : w = 0 := by
    by_contra hn
    have ht' := hp w hn
    rw [swap_pair,hw,neg_zero] at ht'
    exact (lt_irrefl _ ht')
  have hz : ∑ i, k i • twist i = 0 := by
    simpa only [w,map_sum,map_smul,ht,map_zero] using congrArg A hw'
  apply (frame (ordered d₀)).ext
  rintro (i|i)
  · have he := congrArg (fun z : V => z (ordered d₀ (.inr i))) hz
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    simp only [← split_twist g n,split_twist_right,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true] at he
    have hi := congrArg (· * s i) he
    rw [zero_mul] at hi
    change f (frame (ordered d₀) (.inl i)) = 0
    simpa only [k,mul_assoc,hs,mul_one] using hi
  exact h i
end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
