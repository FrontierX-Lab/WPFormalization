import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOrderedSlices

/-! The root marking is determined by its old cusp in each fibre calculation. -/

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

structure OrderedCuts (B : BoundaryList S i L) where
  edge : ∀ e, NeckCut S 1 ((D).edgeCode e)
  outer : ∀ j, ∃ e, (D).destination e = (B.get j).val ∧
    ExitOrderedSlices S i (exterior S.g j.val L) ((D).edgeCode e)
  bend : ∀ e, NeckCut S 2 ((D).bendCode e)
  inner : ∀ k : Kind S.g L, (vacant (kindData S.g L k) ∧
    ∀ e, cutKind hS hd i σ B e (bend e) ≠ k) ∨
    ∃ e, cutKind hS hd i σ B e (bend e) = k ∧
      ReturnOrderedSlices S i (kindData S.g L k) ((D).bendCode e)

def OrderedCuts.simple {hS hd i σ} {B : BoundaryList S i L}
    (K : OrderedCuts hS hd i σ B) : SimpleCuts hS hd i σ B where
  edge := K.edge
  outer j := by
    obtain ⟨e,he,U,P,hp,hh⟩ := K.outer j
    have ha := edge_root hS hd i σ e U
    have hb := second_label hS hd i σ e U
    have hv := based_at U ha (Or.inl (cusp U.b ⟨_,hb⟩)) (by decide)
    exact ⟨e,he,U,P,hp,hh.piecewise hv ha⟩
  bend := K.bend
  inner k := by
    rcases K.inner k with h|⟨e,he,U,P,hp,hh⟩
    · exact Or.inl h
    have ha := bend_root hS hd i σ e U
    have hv := based_at U ha (Or.inr (by decide)) (by decide)
    exact Or.inr ⟨e,he,U,P,hp,hh.piecewise hv ha⟩

end Types
end Fixed

def OrderedSewing : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), ∃ σ : (surface g hg x hx L hL).Reps,
      Nonempty (Fixed.OrderedCuts (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL))

theorem OrderedSewing.placed (h : OrderedSewing) : PlacedGeometry := by
  intro g hg x L hl hx hL
  obtain ⟨σ,⟨K⟩⟩ := h g hg x L hl hx hL
  exact K.simple.slices.places

theorem OrderedSewing.length (h : OrderedSewing) : LengthRecursion := h.placed.length

theorem OrderedSewing.sorted (h : OrderedSewing) (a : PhysicalApproximation) : SortedDVV :=
  h.placed.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
