import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRefine

/-! A localized family of weights for each target chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget


namespace Patch

variable {e : ℕ} {s : Set (RealModel e)}

variable (G : Patch e → Prop) (f : RealModel e → ℝ≥0∞)

def Represents (U : Set (RealModel e)) : Prop :=
  ∃ a : ℕ → Patch e, (∀ n, G (a n)) ∧ ∀ x ∈ U, (∑' n, ((a n).share x : ℝ≥0∞)) = f x

theorem assemble (h₀ : G (empty e))
    (hr : ∀ p, G p → ∀ U hu, G (restrict p U hu))
    (hs : MeasurableSet s)
    (hl : ∀ᵐ x, x ∈ s → ∃ U ∈ 𝓝 x, Represents G f U) :
    ∃ b : ℕ → Patch e, (∀ n, G (b n)) ∧
      ∀ᵐ x, (∑' n, ((b n).share x : ℝ≥0∞)) = s.indicator f x := by
  classical
  let t := {x | x ∈ s ∧ ∃ U ∈ 𝓝 x, Represents G f U}
  have hz : Represents G f ∅ := ⟨fun _ => empty e, fun _ => h₀,fun _ h => h.elim⟩
  have hm (U V) (h : V ⊆ U) (he : Represents G f U) : Represents G f V := by
    obtain ⟨a,ha,hd⟩ := he
    exact ⟨a,ha,fun x hx => hd x (h hx)⟩
  obtain ⟨W,hw,ha,hc,hd⟩ := local_cover (s := t) hz (fun _ h => h.2) hm
  unfold Represents at ha
  choose a hg he using ha
  let b (p : ℕ × ℕ) := restrict (a p.1 p.2) (W p.1 ∩ s) ((hw _).inter hs)
  obtain ⟨r,hg',he'⟩ := enumerate b
  refine ⟨r,fun n => ?_,?_⟩
  · rcases hg' n with h|⟨p,h⟩
    · exact h.symm ▸ h₀
    rw [h]
    exact hr _ (hg _ _) _ _
  filter_upwards [hl] with x hx
  rw [he']
  refine (ENNReal.tsum_prod (f := fun i j : ℕ => ((b (i,j)).share x : ℝ≥0∞))).trans ?_
  by_cases h : x ∈ s
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc (show x ∈ t from ⟨h,hx h⟩))
    rw [Set.indicator_of_mem h,tsum_eq_single i]
    · simpa only [b,restrict,Set.indicator_of_mem (show x ∈ W i ∩ s from ⟨hi,h⟩)] using he i x hi
    intro j hj
    have hh : x ∉ W j ∩ s := fun e => Set.disjoint_left.mp (hd hj) e.1 hi
    simp [b,restrict,Set.indicator_of_notMem hh]
  simp [b,restrict,Set.indicator,h]

end Patch

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
