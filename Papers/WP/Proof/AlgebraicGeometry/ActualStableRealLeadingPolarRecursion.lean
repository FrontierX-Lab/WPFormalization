import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPolarComparison

/-! The remaining geometric inputs are simple gap realizations and fixed child readouts. -/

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

structure SimpleWords (B : BoundaryList S i L) : Prop where
  edge : ∀ e, Nonempty (NeckCut S 1 ((D).edgeCode e))
  bend : ∀ e, Nonempty (NeckCut S 2 ((D).bendCode e))
  inner : ∀ k : Kind S.g L, ¬ vacant (kindData S.g L k) →
    ∃ (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)), cutKind hS hd i σ B e K = k

def SimpleWords.matched {hS hd i σ} {B : BoundaryList S i L}
    (K : SimpleWords hS hd i σ B) (h : Compares S) : MatchedCuts hS hd i σ B where
  edge e := (K.edge e).some
  outer j := by
    obtain ⟨e,he⟩ := (census hS hd i σ).edge_exists _ (B.get j).property
    obtain ⟨U,hU⟩ := match_exit hS hd i σ B h e (K.edge e).some j he
    exact ⟨e,U,he,hU⟩
  bend e := (K.bend e).some
  inner k hk := by
    obtain ⟨e,U,rfl⟩ := K.inner k hk
    obtain ⟨V,hV,hh⟩ := match_return hS hd i σ B h e U
    exact ⟨e,V,hV,hh⟩

end Types
end Fixed

def PolarSewing : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t),
      Fixed.Trinion.Compares (surface g hg x hx L hL) ∧
      ∃ σ : (surface g hg x hx L hL).Reps, Fixed.SimpleWords
        (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL)

theorem PolarSewing.placed (h : PolarSewing) : PlacedGeometry := by
  intro g hg x L hl hx hL
  obtain ⟨hc,σ,K⟩ := h g hg x L hl hx hL
  exact (K.matched hc).ordered.simple.slices.places

theorem PolarSewing.length (h : PolarSewing) : LengthRecursion := h.placed.length

theorem PolarSewing.sorted (h : PolarSewing) (a : PhysicalApproximation) : SortedDVV :=
  h.placed.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
