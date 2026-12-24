import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStarNeck

/-! The geometric recursion with orbit classes read directly from its three incident ends. -/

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

structure StarCuts (B : BoundaryList S i L) where
  edge : ∀ e, NeckCut S 1 ((D).edgeCode e)
  left : ∀ e, Face (edge e)
  exits : ∀ e, Star.Contacts (edge e).extend.D i
    (fun j : Fin 2 => if j = 0 then i else (D).destination e)
  outer : ∀ j, ∃ e, (D).destination e = (B.get j).val ∧
    ExitSlices S (exterior S.g j.val L) ((D).edgeCode e)
  bend : ∀ e, NeckCut S 2 ((D).bendCode e)
  right : ∀ e, Face (bend e)
  returns : ∀ e, Star.Contacts (bend e).extend.D i (fun _ : Fin 1 => i)
  inner : ∀ k : Kind S.g L, (vacant (kindData S.g L k) ∧
    ∀ e, ((bend e).star (returns e)).profile B ≠ k) ∨
    ∃ e, ((bend e).star (returns e)).profile B = k ∧
      ReturnSlices S (kindData S.g L k) ((D).bendCode e)

def StarCuts.graph {hS hd i σ} {B : BoundaryList S i L}
    (K : StarCuts hS hd i σ B) : GraphCuts hS hd i σ B where
  edge := K.edge
  left := K.left
  exits e f h := Star.exterior_iso ((K.edge e).star (K.exits e)) ((K.edge f).star (K.exits f))
    (fun t => by rw [(K.exits e).old_iff t,(K.exits f).old_iff t,h])
  outer := K.outer
  kind e := ((K.bend e).star (K.returns e)).profile B
  bend := K.bend
  right := K.right
  returns e f := Star.classes B ((K.bend e).star (K.returns e)) ((K.bend f).star (K.returns f))
    (fun t => ((K.returns e).old_iff t).trans ((K.returns f).old_iff t).symm)
  inner := K.inner

end Types
end Fixed

def StarSewing : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), ∃ σ : (surface g hg x hx L hL).Reps,
      Nonempty (Fixed.StarCuts (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL))

theorem StarSewing.placed (h : StarSewing) : PlacedGeometry := by
  intro g hg x L hl hx hL
  obtain ⟨σ,⟨K⟩⟩ := h g hg x L hl hx hL
  exact K.graph.slice.places

theorem StarSewing.length (h : StarSewing) : LengthRecursion := h.placed.length

theorem StarSewing.sorted (h : StarSewing) (a : PhysicalApproximation) : SortedDVV :=
  h.placed.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
