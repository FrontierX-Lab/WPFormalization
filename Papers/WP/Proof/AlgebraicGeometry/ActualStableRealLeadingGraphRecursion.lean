import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingGraphClasses

/-! The geometric recursion with labelled cut graphs in place of orbit assumptions. -/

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

structure GraphCuts (B : BoundaryList S i L) where
  edge : ∀ e, NeckCut S 1 ((D).edgeCode e)
  left : ∀ e, Face (edge e)
  exits : ∀ e f, (D).destination e = (D).destination f → SameGraph (edge e) (edge f)
  outer : ∀ j, ∃ e, (D).destination e = (B.get j).val ∧
    ExitSlices S (exterior S.g j.val L) ((D).edgeCode e)
  kind : (D).Bend → Kind S.g L
  bend : ∀ e, NeckCut S 2 ((D).bendCode e)
  right : ∀ e, Face (bend e)
  returns : ∀ e f, kind e = kind f ↔ SameGraph (bend e) (bend f)
  inner : ∀ k : Kind S.g L, (vacant (kindData S.g L k) ∧ ∀ e, kind e ≠ k) ∨
    ∃ e, kind e = k ∧ ReturnSlices S (kindData S.g L k) ((D).bendCode e)

def GraphCuts.slice {hS hd i σ} {B : BoundaryList S i L}
    (K : GraphCuts hS hd i σ B) : SliceCuts hS hd i σ B where
  exits e f h := (edge_class hS hd i σ e f (K.left e) (K.left f) h).mp (K.exits e f h)
  outer := K.outer
  kind := K.kind
  returns e f := (K.returns e f).trans (bend_class hS hd i σ e f (K.right e) (K.right f))
  inner := K.inner

end Types
end Fixed

def GraphSewing : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), ∃ σ : (surface g hg x hx L hL).Reps,
      Nonempty (Fixed.GraphCuts (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL))

theorem GraphSewing.placed (h : GraphSewing) : PlacedGeometry := by
  intro g hg x L hl hx hL
  obtain ⟨σ,⟨K⟩⟩ := h g hg x L hl hx hL
  exact K.slice.places

theorem GraphSewing.length (h : GraphSewing) : LengthRecursion := h.placed.length

theorem GraphSewing.sorted (h : GraphSewing) (a : PhysicalApproximation) : SortedDVV :=
  h.placed.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
