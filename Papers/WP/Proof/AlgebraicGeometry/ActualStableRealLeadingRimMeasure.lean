import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingActualRestriction

/-! Exact restriction on the original reference suffices for the target volume integrals. -/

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

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E} {A : Adapted S V w pr}

def Adapted.Rim.Measures (C : A.Rim) (Y : E → Description) : Prop :=
  ∀ x : PositiveLengths r, ∃ (m : ℕ) (Z : Fin m → Fixed) (B : Parts A.D Z),
    Y (V.read x) = labelsOf Z x ∧ Nonempty (C.Restriction x B)

theorem Adapted.Rim.Measures.geometric {Y : E → Description} {C : A.Rim}
    (h : C.Measures Y) : Geometric S V Y w pr := by
  refine ⟨A,fun x => ?_⟩
  obtain ⟨m,Z,B,he,⟨K⟩⟩ := h x
  exact ⟨m,Z,B,he,⟨K.sewing⟩⟩

namespace NeckWords

def Supported (K : NeckWords S r w) : Prop := ∀ j, OnShore w K.pants (K.slot.symm (.inl j))

def outerRim (K : NeckWords S 1 w) (G : Offsets S) (h : K.Supported) :
    (G.changed (K.outer (exists_chart K.pants).some)).Rim where
  pants := K.pants
  F := (exists_chart K.pants).some
  base := rfl
  covariant := K.covariant (exists_chart K.pants).some
  shore := h

def innerRim (K : NeckWords S 2 w) (G : Offsets S) (h : K.Supported) :
    (G.changed (K.inner (exists_chart K.pants).some)).Rim where
  pants := K.pants
  F := (exists_chart K.pants).some
  base := rfl
  covariant := K.covariant (exists_chart K.pants).some
  shore := h

end NeckWords

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
