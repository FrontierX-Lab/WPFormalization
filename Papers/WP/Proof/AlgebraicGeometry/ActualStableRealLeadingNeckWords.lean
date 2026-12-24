import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPantsRead

/-! A simple reference cut extending the ordered neck words fixes the parent FN chart. -/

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



open WP.External.HyperbolicPacking WP.V5.Local.BorderedSource WP.V5.Stage1.DisjointCarriers


open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open BasedPair

/-- An exit has the single interior neck b a. A return has b and b a, in this order. -/
structure NeckWords (S : Fixed) (r : ℕ) (w : S.Words) where
  a : Deck S.Source.val
  b : Deck S.Source.val
  names : BasedPair.label a b = w
  pants : S.Decomposition
  D : MulticurveCutData S.n r
  slot : Fin (pantsDimension S.g S.n) ≃ Fin r ⊕ CutFNChildSlot D
  neck : ∀ j : Fin r, pslConjugateOrInverse (if 1 < r ∧ j.val = 0 then b else b * a)
    (cutAxis pants D slot j)

namespace NeckWords

variable {w : S.Words}

def outer (K : NeckWords S 1 w) (F : BorderedWP.ClassicalFNCoordinates K.pants S.L) :
    Adapted S LengthView.one w Prod.snd :=
  fromPants F K.slot (by
    intro y
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
    have h := K.neck 0
    rw [ite_eq_right (by decide)] at h
    change (fnRead K.pants F K.D K.slot (BorderedWP.toMarkedClass ρ)).1.val 0 = _
    rw [read_axis F K.slot ρ 0 h]
    exact (congrArg (fun v => (BasedPair.lengths ρ v).2) K.names))

def inner (K : NeckWords S 2 w) (F : BorderedWP.ClassicalFNCoordinates K.pants S.L) :
    Adapted S LengthView.two w id :=
  fromPants F K.slot (by
    intro y
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
    have h := K.neck 0
    have k := K.neck 1
    rw [ite_eq_left (by decide)] at h
    rw [ite_eq_right (by decide)] at k
    change ((fnRead K.pants F K.D K.slot (BorderedWP.toMarkedClass ρ)).1.val 0,
      (fnRead K.pants F K.D K.slot (BorderedWP.toMarkedClass ρ)).1.val 1) = _
    rw [read_axis F K.slot ρ 0 h,read_axis F K.slot ρ 1 k]
    exact congrArg (BasedPair.lengths ρ) K.names)

variable (K : NeckWords S r w) (F : BorderedWP.ClassicalFNCoordinates K.pants S.L)

def join (x : PositiveLengths r) (u : Raw K.D) : S.X :=
  F.chart.symm ((cutFNPositiveCoordinates K.D K.slot).symm (x,u))

theorem join_read (x : PositiveLengths r) (u : Raw K.D) :
    fnRead K.pants F K.D K.slot (K.join F x u) = (x,u) := by
  simp only [fnRead,join,comp_apply,Homeomorph.apply_symm_apply,MeasurableEquiv.apply_symm_apply]

theorem join_injective (x : PositiveLengths r) : Injective (K.join F x) := by
  intro u v h
  have he := K.join_read F x u
  rw [h,K.join_read] at he
  exact (Prod.mk.inj he).2.symm

end NeckWords

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
