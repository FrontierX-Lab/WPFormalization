import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnPlot

/-! Elementary coordinate bounds for one full period of a transverse cutoff. -/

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

local notation "L₀" => I₀ → ℝ
variable (A : Phase h p q)

def turnBox (m : ℕ) : Set ((L₀) × (L₀)) :=
  Icc (fun _ => ((m:ℝ) + 1)⁻¹) (fun _ => (m:ℝ) + 1) ×ˢ
  Icc (fun _ => -((m:ℝ) + 1)) (fun _ => (m:ℝ) + 1)

theorem turnBox_compact (m : ℕ) : IsCompact (turnBox (g := g) (n := n) m) :=
  isCompact_Icc.prod isCompact_Icc

theorem turnBox_pos (m : ℕ) : turnBox (g := g) (n := n) m ⊆ fnPositiveCone g n :=
  fun _ hv i => lt_of_lt_of_le (by positivity) (hv.1.1 i)

theorem turnBox_bound (i : I₀) (m : ℕ) (l r : L₀) (hl : ∀ j, 0 < l j)
    (hc : turnRest i m l r ≠ 0) (ht : r i / l i ∈ Icc (-1) 1) :
    (l,r) ∈ turnBox (g := g) (n := n) m := by
  have hh : turnCost i l r < (m : ℝ) := by
    by_contra! h
    apply hc
    rw [turnRest,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero,zero_mul]
  have hb (j : I₀) : l j + (l j)⁻¹ + (if j = i then 0 else (r j)^2) < (m:ℝ) := by
    refine lt_of_le_of_lt (Finset.single_le_sum (f := fun a =>
      l a + (l a)⁻¹ + if a = i then 0 else (r a)^2) ?_ (Finset.mem_univ j)) hh
    intro a _
    have := hl a
    split <;> positivity
  have hb' (j : I₀) : ((m:ℝ) + 1)⁻¹ ≤ l j ∧ l j ≤ (m:ℝ) + 1 := by
    have hp := hl j
    have hi := inv_pos.mpr hp
    have ht := hb j
    have hn : (l j)⁻¹ < (m:ℝ) + 1 := by split at ht <;> nlinarith
    exact ⟨(inv_lt_comm₀ (by positivity) hp).mpr hn |>.le,by split at ht <;> nlinarith⟩
  have hr (j : I₀) : -((m:ℝ) + 1) ≤ r j ∧ r j ≤ (m:ℝ) + 1 := by
    by_cases he : j = i
    · subst j
      have hu := (le_div_iff₀ (hl i)).mp ht.1
      have hv := (div_le_iff₀ (hl i)).mp ht.2
      constructor <;> linarith only [hu,hv,(hb' i).2]
    have hv := hb j
    rw [ite_eq_right he] at hv
    constructor <;> nlinarith [hl j,inv_pos.mpr (hl j)]
  exact ⟨⟨fun j => (hb' j).1,fun j => (hb' j).2⟩,fun j => (hr j).1,fun j => (hr j).2⟩

theorem rest_compact :
    ∃ K : Set X₀, IsCompact K ∧ ∀ x, rest h A x ≠ 0 → phase h A x ∈ Icc (-1) 1 → x ∈ K := by
  let K := turnBox (g := g) (n := n) A.level
  let F := (intrinsicFN A.F).chart
  let J : K → PositiveFNDomain g n := fun v => ⟨v.val,turnBox_pos A.level v.property⟩
  have hJ : Continuous J := continuous_subtype_val.subtype_mk _
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (turnBox_compact A.level)
  refine ⟨Set.range (F.symm ∘ J),isCompact_range (F.symm.continuous.comp hJ),fun x hx ht => ?_⟩
  have hv : (F x).val ∈ K := by
    have he : (F x).val = ((fun i => cuff A.D i x),raw (intrinsicFN A.F) x) :=
      Prod.ext (funext (chart_length (intrinsicFN A.F) x)) rfl
    rw [he]
    exact turnBox_bound A.j A.level _ _ (phase_positive h A x) hx ht
  exact ⟨⟨_,hv⟩,F.symm_apply_apply x⟩

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
