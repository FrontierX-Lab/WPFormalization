import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNeckClasses

/-! Reduce geometric recursion to simplicity and one sewn representative of each stable type. -/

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

structure SimpleCuts (B : BoundaryList S i L) where
  edge : ∀ e, NeckCut S 1 ((D).edgeCode e)
  outer : ∀ j, ∃ e, (D).destination e = (B.get j).val ∧
    ExitSlices S (exterior S.g j.val L) ((D).edgeCode e)
  bend : ∀ e, NeckCut S 2 ((D).bendCode e)
  inner : ∀ k : Kind S.g L, (vacant (kindData S.g L k) ∧
    ∀ e, cutKind hS hd i σ B e (bend e) ≠ k) ∨
    ∃ e, cutKind hS hd i σ B e (bend e) = k ∧
      ReturnSlices S (kindData S.g L k) ((D).bendCode e)

def SimpleCuts.slices {hS hd i σ} {B : BoundaryList S i L}
    (K : SimpleCuts hS hd i σ B) : SliceCuts hS hd i σ B where
  exits e t := (exit_iff hS hd i σ e t (K.edge e) (K.edge t)).mp
  outer := K.outer
  kind e := cutKind hS hd i σ B e (K.bend e)
  returns e t := return_iff hS hd i σ B e t (K.bend e) (K.bend t)
  inner := K.inner

end Types
end Fixed

def SimpleSewing : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), ∃ σ : (surface g hg x hx L hL).Reps,
      Nonempty (Fixed.SimpleCuts (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL))

theorem SimpleSewing.placed (h : SimpleSewing) : PlacedGeometry := by
  intro g hg x L hl hx hL
  obtain ⟨σ,⟨K⟩⟩ := h g hg x L hl hx hL
  exact K.slices.places

theorem SimpleSewing.length (h : SimpleSewing) : LengthRecursion := h.placed.length

theorem SimpleSewing.sorted (h : SimpleSewing) (a : PhysicalApproximation) : SortedDVV :=
  h.placed.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
