import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetRest

/-! Compact support after reducing the remaining twist coordinates by integral turns. -/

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

theorem sheetRest_compact :
    ∃ K : Set X₀, IsCompact K ∧ ∀ x, sheetRest h A x ≠ 0 → phase h A x ∈ Icc (-1) 1 →
      (∀ i, i ≠ A.j → |raw (intrinsicFN A.F) x i| ≤ cuff A.D i x) → x ∈ K := by
  let K := turnBox (g := g) (n := n) A.level
  let F := (intrinsicFN A.F).chart
  let J : K → PositiveFNDomain g n := fun v => ⟨v.val,turnBox_pos A.level v.property⟩
  have hJ : Continuous J := continuous_subtype_val.subtype_mk _
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (turnBox_compact A.level)
  refine ⟨Set.range (F.symm ∘ J),isCompact_range (F.symm.continuous.comp hJ),fun x hx ht hr => ?_⟩
  have hv : (F x).val ∈ K := by
    have he : (F x).val = ((fun i => cuff A.D i x),raw (intrinsicFN A.F) x) :=
      Prod.ext (funext (chart_length (intrinsicFN A.F) x)) rfl
    rw [he]
    have hh : (fun i => cuff A.D i x, (0 : L₀)) ∈ turnBox (g := g) (n := n) A.level := by
      refine turnBox_bound A.j A.level _ _ (phase_positive h A x)
        (left_ne_zero_of_mul hx) ?_
      simp
    have hu (i : I₀) : |raw (intrinsicFN A.F) x i| ≤ cuff A.D i x := by
      by_cases hi : i = A.j
      · subst i
        have h₁ := (le_div_iff₀ (phase_positive h A x A.j)).mp ht.1
        have h₂ := (div_le_iff₀ (phase_positive h A x A.j)).mp ht.2
        exact abs_le.mpr ⟨by simpa using h₁,by simpa using h₂⟩
      exact hr i hi
    have hr' (i) := abs_le.mp ((hu i).trans (hh.1.2 i))
    exact ⟨hh.1,fun j => (hr' j).1,fun j => (hr' j).2⟩
  exact ⟨⟨_,hv⟩,F.symm_apply_apply x⟩

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
