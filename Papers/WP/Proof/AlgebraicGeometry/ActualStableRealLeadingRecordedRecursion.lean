import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRecorded

/-! Volume recursion from labelled trivalent chambers and their restricted FN charts. -/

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

structure RecordedCuts (B : BoundaryList S i L) where
  exits : ∀ e f : (D).Edge, (D).destination e = (D).destination f →
    ∃ u : S.G, u • (D).edgeCode e = (D).edgeCode f
  outer : ∀ j, ∃ e, (D).destination e = (B.get j).val ∧
    ExitCharts S (exterior S.g j.val L) ((D).edgeCode e)
  kind : (D).Bend → Kind S.g L
  returns : ∀ e f, kind e = kind f ↔ ∃ u : S.G, u • (D).bendCode e = (D).bendCode f
  inner : ∀ k : Kind S.g L, (vacant (kindData S.g L k) ∧ ∀ e, kind e ≠ k) ∨
    ∃ e, kind e = k ∧ ReturnCharts S (kindData S.g L k) ((D).bendCode e)

def RecordedCuts.root {hS hd i σ} {B : BoundaryList S i L}
    (K : RecordedCuts hS hd i σ B) : HolonomyCuts hS hd i σ B where
  exits := K.exits
  outer j := by
    obtain ⟨e,h,hg⟩ := K.outer j
    exact ⟨e,h,hg.holonomy⟩
  kind := K.kind
  returns := K.returns
  inner k := by
    rcases K.inner k with h|⟨e,h,hg⟩
    · exact Or.inl h
    exact Or.inr ⟨e,h,hg.holonomy⟩

end Types
end Fixed

def RecordedSewing : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t), ∃ σ : (surface g hg x hx L hL).Reps,
      Nonempty (Fixed.RecordedCuts (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL))

theorem RecordedSewing.holonomy (h : RecordedSewing) : HolonomySewing := by
  intro g hg x L hl hx hL
  obtain ⟨σ,⟨K⟩⟩ := h g hg x L hl hx hL
  exact ⟨σ,⟨K.root⟩⟩

theorem RecordedSewing.length (h : RecordedSewing) : LengthRecursion := h.holonomy.length

theorem RecordedSewing.sorted (h : RecordedSewing) (a : PhysicalApproximation) : SortedDVV :=
  h.holonomy.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
