import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCompare

/-! Only stable labelled types require representatives for the geometric sewing formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}

variable {m : ℕ} {Z : Fin m → Fixed} {D : MulticurveCutData n r}

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}

section Types
variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps) {L : List ℝ}
local notation "D" => census hS hd i σ

open Trinion

structure MatchedCuts (B : BoundaryList S i L) where
  edge : ∀ e, NeckCut S 1 ((D).edgeCode e)
  outer : ∀ j, ∃ (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e))
    (h : (D).destination e = (B.get j).val), ExitMatch hS hd i σ B e K j h
  bend : ∀ e, NeckCut S 2 ((D).bendCode e)
  inner : ∀ k : Kind S.g L, ¬ vacant (kindData S.g L k) →
    ∃ (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)),
      cutKind hS hd i σ B e K = k ∧ ReturnMatch hS hd i σ B e K

def MatchedCuts.ordered {hS hd i σ} {B : BoundaryList S i L}
    (K : MatchedCuts hS hd i σ B) : OrderedCuts hS hd i σ B where
  edge := K.edge
  outer j := by
    obtain ⟨e,U,h,hh⟩ := K.outer j
    exact ⟨e,h,exit_compare hS hd i σ B e U j h hh⟩
  bend := K.bend
  inner k := by
    by_cases h : vacant (kindData S.g L k)
    · refine Or.inl ⟨h,fun e he => ?_⟩
      rw [← he] at h
      exact realized_stable hS hd i σ B e (K.bend e) h
    obtain ⟨e,U,rfl,hh⟩ := K.inner k h
    exact Or.inr ⟨e,type_independent hS hd i σ B e (K.bend e) U,
      return_compare hS hd i σ B e U hh⟩

end Types
end Fixed

def MatchedSewing : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), ∃ σ : (surface g hg x hx L hL).Reps,
      Nonempty (Fixed.MatchedCuts (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL))

theorem MatchedSewing.placed (h : MatchedSewing) : PlacedGeometry := by
  intro g hg x L hl hx hL
  obtain ⟨σ,⟨K⟩⟩ := h g hg x L hl hx hL
  exact K.ordered.simple.slices.places

theorem MatchedSewing.length (h : MatchedSewing) : LengthRecursion := h.placed.length

theorem MatchedSewing.sorted (h : MatchedSewing) (a : PhysicalApproximation) : SortedDVV :=
  h.placed.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
