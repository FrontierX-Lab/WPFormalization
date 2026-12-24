import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFamily

/-! Differentiating smooth parameter integrals around a complete circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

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

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set E} {B : E × ℝ → W}

def angular (B : E × ℝ → W) (p : E) := ∫ t in (0 : ℝ)..2 * π, B (p, t)

def angularD (B : E × ℝ → W) (p : E × ℝ) :=
  (fderiv ℝ B p).comp (ContinuousLinearMap.inl ℝ E ℝ)

def OnCircle (B : E × ℝ → W) (U : Set E) : Prop :=
  ∀ p ∈ U, ∀ t ∈ uIcc (0 : ℝ) (2 * π), ContDiffAt ℝ ∞ B (p, t)

theorem angular_smooth (h : OnCircle B U) : OnCircle (angularD B) U := by
  intro p hp t ht
  exact ((h p hp t ht).fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_comp contDiffAt_const

theorem angular_continuous (h : OnCircle B U) {p : E} (hp : p ∈ U) :
    ContinuousOn (fun t : ℝ => B (p, t)) (uIcc (0 : ℝ) (2 * π)) := by
  intro t ht
  exact ((h p hp t ht).continuousAt.comp (f := fun s : ℝ => (p, s))
    (by fun_prop)).continuousWithinAt

theorem angular_measurable (h : OnCircle B U) {p : E} (hp : p ∈ U) :
    AEStronglyMeasurable (fun t : ℝ => B (p, t)) (volume.restrict (uIoc (0 : ℝ) (2 * π))) :=
  ((angular_continuous h hp).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc

variable [LocallyCompactSpace E]

theorem angular_derivative (ho : IsOpen U) (h : OnCircle B U) {p : E} (hp : p ∈ U) :
    HasFDerivAt (angular B) (angular (angularD B) p) p := by
  obtain ⟨K,hk,hi,hs⟩ := exists_compact_subset ho hp
  have hd := angular_smooth h
  have hc : ContinuousOn (fun q : E × ℝ => angularD B (q.1, q.2)) (K ×ˢ uIcc (0 : ℝ) (2 * π)) := by
    intro q hq
    exact ((hd q.1 (hs hq.1) q.2 hq.2).continuousAt.comp
      (f := fun r : E × ℝ => (r.1, r.2)) (by fun_prop)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.prod isCompact_uIcc).exists_bound_of_continuousOn hc
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => B (y, t)) (F' := fun y t => angularD B (y, t))
    (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hi)
  · exact (ho.eventually_mem hp).mono fun _ hy => angular_measurable h hy
  · exact (angular_continuous h hp).intervalIntegrable
  · exact angular_measurable hd hp
  · exact Eventually.of_forall fun t ht y hy => hC (y, t) ⟨hy,uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  exact Eventually.of_forall fun t ht y hy =>
    ((h _ (hs hy) t (uIoc_subset_uIcc ht)).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y t)

theorem angular_integral (ho : IsOpen U) (h : OnCircle B U) : ContDiffOn ℝ ∞ (angular B) U := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing W with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hp => (angular_derivative ho h hp).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun _ hp => (angular_derivative ho h hp).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    exact (ih (angular_smooth h)).congr (fun _ hp => (angular_derivative ho h hp).fderiv)



end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
