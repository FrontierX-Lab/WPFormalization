import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyBump

/-! A finite partition in total-space charts, supported on the same compact sets. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

namespace FamilyBump

variable (P j) in
def SmoothOnGerms (f : Place → ℝ) : Prop :=
  ∀ {H : Total → Place} {r : Place → Total} {q : Total},
    FamilyGerm (P := P) (j := j) H r q → ContDiffAt ℝ ∞ (f ∘ H) q

theorem partition {α : Type} (B : α → FamilyBump P j) (s : Finset α) :
    ∃ f : α → Place → ℝ, (∀ i, SmoothOnGerms P j (f i)) ∧
      ∀ t : Place, (∃ i ∈ s, (B i).ext t = 1) → ∑ i ∈ s, (B i).ext t * f i t = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, fun _ _ _ _ _ => contDiffAt_const, ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨f, hf, he⟩ := ih
    let g := fun l t => if l = i then (1 : ℝ) else (1 - (B i).ext t) * f l t
    refine ⟨g, ?_, ?_⟩
    · intro l H r q hq
      by_cases h : l = i
      · simp only [g, h, ite_eq_left, Function.comp_def]
        exact contDiffAt_const
      simp only [g, ite_eq_right h, Function.comp_def]
      exact (contDiffAt_const.sub ((B i).ext_smooth hq)).mul (hf l hq)
    intro t ht
    rw [Finset.sum_insert hi, show g i t = 1 from ite_eq_left rfl, mul_one]
    have h₀ : ∑ l ∈ s, (B l).ext t * g l t =
        (1 - (B i).ext t) * ∑ l ∈ s, (B l).ext t * f l t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      have hn : l ≠ i := fun h => hi (h ▸ hl)
      rw [show g l t = _ from ite_eq_right hn, mul_left_comm]
    rw [h₀]
    obtain ⟨l, hl, he'⟩ := ht
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [he', sub_self, zero_mul, add_zero]
    rw [he t ⟨l, hl, he'⟩, mul_one, add_sub_cancel]

theorem smooth_weight (B : FamilyBump P j) {f : Place → ℝ} (h : SmoothOnGerms P j f) :
    ContDiff ℝ ∞ (B.val * (f ∘ B.chart)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ tsupport B.val
  · exact B.smooth.contDiffAt.mul (h (B.germ q hq))
  exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    (((notMem_tsupport_iff_eventuallyEq.mp hq).mul EventuallyEq.rfl).trans
      (EventuallyEq.of_eq (zero_mul _)))

end FamilyBump
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
