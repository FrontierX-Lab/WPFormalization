import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnCover

/-! A finite triangular partition with a smooth ratio at vanishing orbit mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

def activate (x : ℝ) := Real.smoothTransition (2*x-1)

def portion (x : ℝ) := activate x / x

theorem activate_zero {x : ℝ} (hx : x ≤ 1 / 2) : activate x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem activate_one {x : ℝ} (hx : 1 ≤ x) : activate x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem activate_smooth : ContDiff ℝ ∞ activate :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem portion_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ portion x :=
  div_nonneg (Real.smoothTransition.nonneg _) hx

theorem portion_smooth (x : ℝ) : ContDiffAt ℝ ∞ portion x := by
  by_cases hx : x = 0
  · have hh : x < 1 / 2 := by rw [hx]; norm_num
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hh] with z hz
    simp only [portion,activate_zero hz.le,zero_div]
  exact activate_smooth.contDiffAt.div contDiffAt_id hx

theorem portion_mul (x : ℝ) : portion x * x = activate x := by
  by_cases hx : x = 0
  · rw [hx,mul_zero,activate_zero (by norm_num)]
  exact div_mul_cancel₀ _ hx

variable {I : Type} (e : I ↪ ℕ)

def before (m : ℕ) : Finset I :=
  ((Set.finite_Iio m).preimage e.injective.injOn).toFinset

theorem mem_before {i : I} {m : ℕ} : i ∈ before e m ↔ e i < m := by
  rw [before,Set.Finite.mem_toFinset]
  rfl

def allocation (v : I → ℝ) (i : I) : ℝ :=
  (∏ j ∈ before e (e i), (1 - activate (v j))) * portion (v i)

theorem allocation_nonneg {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (i : I) :
    0 ≤ allocation e v i :=
  mul_nonneg (Finset.prod_nonneg fun _ _ =>
    sub_nonneg.mpr (Real.smoothTransition.le_one _)) (portion_nonneg (hv i))

theorem allocation_stop {v : I → ℝ} {j : I} (hj : 1 ≤ v j) {i : I} (hi : e j < e i) :
    allocation e v i = 0 := by
  have hh : ∏ k ∈ before e (e i), (1 - activate (v k)) = 0 :=
    Finset.prod_eq_zero (mem_before e |>.mpr hi) (by rw [activate_one hj,sub_self])
  rw [allocation,hh,zero_mul]

theorem allocation_sum (v : I → ℝ) (m : ℕ) :
    (∑ i ∈ before e m, allocation e v i * v i) =
      1 - ∏ i ∈ before e m, (1 - activate (v i)) := by
  classical
  induction m with
  | zero =>
    have hh : before e 0 = ∅ := by ext; simp [mem_before]
    simp [hh]
  | succ m ih =>
    by_cases hh : ∃ i, e i = m
    · obtain ⟨i,hi⟩ := hh
      have he : before e (m+1) = insert i (before e m) := by
        ext j
        rw [mem_before,Finset.mem_insert,mem_before,Nat.lt_succ_iff,le_iff_eq_or_lt,
          ← hi,e.injective.eq_iff]
      have hn : i ∉ before e m := by rw [mem_before,hi]; exact lt_irrefl _
      rw [he,Finset.sum_insert hn,Finset.prod_insert hn,ih,allocation,hi,mul_assoc,
        portion_mul]
      ring
    have he : before e (m+1) = before e m := by
      ext i
      rw [mem_before,mem_before,Nat.lt_succ_iff,le_iff_eq_or_lt,or_iff_right (fun h => hh ⟨i,h⟩)]
    rwa [he]

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
