import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedAction

/-! Holomorphic parameter integrals over the real unit interval. -/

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
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {U : Set E} {B : E × ℂ → W}

def inTime (B : E × ℂ → W) (p : E) := ∫ t in (0:ℝ)..1, B (p,t)

def familyD (B : E × ℂ → W) (p : E × ℂ) :=
  (fderiv ℂ B p).comp (ContinuousLinearMap.inl ℂ E ℂ)

def OnTimes (B : E × ℂ → W) (U : Set E) : Prop :=
  ∀ p ∈ U, ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℂ ∞ B (p,t)

theorem family_smooth (h : OnTimes B U) : OnTimes (familyD B) U := by
  intro p hp t ht
  exact ((h p hp t ht).fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_comp contDiffAt_const

theorem family_continuous (h : OnTimes B U) {p : E} (hp : p ∈ U) :
    ContinuousOn (fun t : ℝ => B (p,t)) (uIcc (0 : ℝ) 1) := by
  intro t ht
  exact ((h p hp t ht).continuousAt.comp (f := fun s : ℝ => (p,(s:ℂ)))
    (by fun_prop)).continuousWithinAt

theorem family_measurable (h : OnTimes B U) {p : E} (hp : p ∈ U) :
    AEStronglyMeasurable (fun t : ℝ => B (p,t)) (volume.restrict (uIoc (0:ℝ) 1)) :=
  ((family_continuous h hp).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc

variable [LocallyCompactSpace E]

theorem inTime_derivative (ho : IsOpen U) (h : OnTimes B U) {p : E} (hp : p ∈ U) :
    HasFDerivAt (inTime B) (inTime (familyD B) p) p := by
  obtain ⟨K,hk,hi,hs⟩ := exists_compact_subset ho hp
  have hd := family_smooth h
  have hc : ContinuousOn (fun q : E × ℝ => familyD B (q.1,q.2)) (K ×ˢ uIcc (0 : ℝ) 1) := by
    intro q hq
    exact ((hd q.1 (hs hq.1) q.2 hq.2).continuousAt.comp
      (f := fun r : E × ℝ => (r.1,(r.2:ℂ))) (by fun_prop)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.prod isCompact_uIcc).exists_bound_of_continuousOn hc
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => B (y,(t:ℂ))) (F' := fun y t => familyD B (y,(t:ℂ)))
    (bound := fun _ => C) (mem_interior_iff_mem_nhds.mp hi)
  · exact (ho.eventually_mem hp).mono fun _ hy => family_measurable h hy
  · exact (family_continuous h hp).intervalIntegrable
  · exact family_measurable hd hp
  · exact Eventually.of_forall fun t ht y hy => hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  exact Eventually.of_forall fun t ht y hy =>
    ((h _ (hs hy) t (uIoc_subset_uIcc ht)).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y (t:ℂ))

theorem inTime_smooth (ho : IsOpen U) (h : OnTimes B U) : ContDiffOn ℂ ∞ (inTime B) U := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing W with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hp => (inTime_derivative ho h hp).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun _ hp => (inTime_derivative ho h hp).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    exact (ih (family_smooth h)).congr (fun _ hp => (inTime_derivative ho h hp).fderiv)


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
