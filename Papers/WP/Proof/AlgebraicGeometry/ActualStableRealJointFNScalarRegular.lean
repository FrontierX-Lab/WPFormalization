import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTwistRank

/-! Recover the strict Jacobian and its orientation from a scalar twist identity. -/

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

open Pieces.Moving ContinuousAlternatingMap
namespace SmoothCurves
local notation "R" => comparisons hr

namespace Scalar
variable {hr} {L : Fin n → ℝ} (P : Scalar hr L)
local notation "C" => complexAtlas hr
local notation "Arr" => Arrow (comparisons hr)

def Positive (i : Idx) (x : V) : Prop :=
  ∀ v, v ≠ 0 → 0 < P.levi i x v (rotation d₀ v)

def TwistEquations (i : Idx) (x : V) (f : V → V) : Prop :=
  ContDiffAt ℝ 1 f x ∧ ∀ j : Fin d₀, ∃ (T : V) (s : ℝ), s * s = 1 ∧
    fderiv ℝ f x T = twist j ∧
      ∀ v, P.levi i x v T = s * (split g n (fderiv ℝ f x v)).1 j

theorem regular (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) (f : V → V)
    (hp : P.Positive i x) (h : P.TwistEquations i x f) :
    RegularAt g n f (P.metrics.curvature L i x) x := by
  let α := P.metrics.curvature L i x
  have he (u v : V) : α ![u,v] = P.levi i x u v := P.curvature_apply i hx u v
  have hα (v : V) (hv : v ≠ 0) : 0 < α ![v, rotation d₀ v] := by
    rw [he]
    exact hp v hv
  obtain ⟨hf,ht⟩ := h
  choose T s hs hT hc using ht
  let D := fderiv ℝ f x
  have hu : Function.Surjective D.toLinearMap :=
    twist_rank α D.toLinearMap hα T s hs hT fun j v => (he v (T j)).trans (hc j v)
  let A := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hu))
    (LinearMap.range_eq_top.mpr hu)
  refine ⟨A,hf.hasStrictFDerivAt one_ne_zero,⟨s,hs,?_⟩,?_⟩
  · intro j u
    have hA : A.symm (twist j) = T j := A.symm_apply_eq.mpr (hT j).symm
    change α ![A.symm u,A.symm (twist j)] = _
    rw [hA,he,hc,show fderiv ℝ f x (A.symm u) = u from A.apply_symm_apply u]
  · apply PositiveLevi.nonneg α
    · intro u v
      rw [he,he,P.levi_rotate i hx]
    intro v
    by_cases h₀ : v = 0
    · subst v
      rw [_root_.map_zero]
      linarith [swap_pair α 0 0]
    exact (hα v h₀).le

end Scalar
end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
