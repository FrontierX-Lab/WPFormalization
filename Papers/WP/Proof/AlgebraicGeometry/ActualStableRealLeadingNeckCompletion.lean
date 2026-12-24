import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRimMeasure

/-! Allow any completion of the ordered physical necks, keeping every selected axis unchanged. -/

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



open WP.V5.Local.BorderedSource

namespace NeckCut

variable {w : S.Words} (K : NeckCut S r w)

def Completion := {P : S.Decomposition // ∀ j,
  P.axis (K.extend.slot.symm (.inl j)) = K.extend.pants.axis (K.extend.slot.symm (.inl j))}

def defaultCompletion : K.Completion := ⟨K.extend.pants,fun _ => rfl⟩

def selected (P : K.Completion) : NeckWords S r w where
  a := K.extend.a
  b := K.extend.b
  names := K.extend.names
  pants := P.val
  D := K.extend.D
  slot := K.extend.slot
  neck j := by
    unfold cutAxis
    rw [P.property j]
    exact K.extend.neck j

end NeckCut

def OneNeck (S : Fixed) (Y : ℝ → Description) (w : S.Words) : Prop :=
  ∃ (K : NeckCut S 1 w) (P : K.Completion) (G : Offsets S) (h : (K.selected P).Supported),
    ((K.selected P).outerRim G h).Measures Y

def TwoNecks (S : Fixed) (Y : ℝ × ℝ → Description) (w : S.Words) : Prop :=
  ∃ (K : NeckCut S 2 w) (P : K.Completion) (G : Offsets S) (h : (K.selected P).Supported),
    ((K.selected P).innerRim G h).Measures Y

theorem OneNeck.geometric {Y : ℝ → Description} {w : S.Words} (h : OneNeck S Y w) :
    Geometric S LengthView.one Y w Prod.snd := by
  obtain ⟨K,P,G,hh,hg⟩ := h
  exact hg.geometric

theorem TwoNecks.geometric {Y : ℝ × ℝ → Description} {w : S.Words} (h : TwoNecks S Y w) :
    Geometric S LengthView.two Y w id := by
  obtain ⟨K,P,G,hh,hg⟩ := h
  exact hg.geometric

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
