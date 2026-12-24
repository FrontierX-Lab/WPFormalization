import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingReadWords
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPairInjective

/-! One reference pair per cut suffices to determine its marked orbit and readings. -/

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




namespace Occupation

variable {S : Fixed} {E : Type} [MeasurableSpace E] {μ : Measure E} {D : E → Description}
    (A : Occupation S μ D) (w : S.Words)

def Seed (v : E → ℝ × ℝ) : Prop :=
  match A with
  | .chart c => c.H = MulAction.stabilizer S.G w ∧
    ∀ y, v (c.read y) = readWords (S := S) y w
  | .empty _ => True

def members : Set S.Words :=
  match A with
  | .chart _ => MulAction.orbit S.G w
  | .empty _ => ∅

def code : (B : Occupation S μ D) → B.Index → S.Words
  | .chart _, e => e.out • w
  | .empty _, e => Empty.elim e

variable {w} {v : E → ℝ × ℝ}

theorem Seed.reading (hw : A.Seed w v) (e : A.Index) (y : S.X) :
    v (A.read e y) = readWords (S := S) y (code w A e) := by
  cases A with
  | empty _ => exact Empty.elim e
  | chart C =>
    rw [read, hw.2, readWords_move]
    rfl

theorem Seed.one_to_one (hw : A.Seed w v) : Injective (code w A) := by
  cases A with
  | empty _ => exact fun e => Empty.elim e
  | chart C =>
    intro a b h
    change a.out • w = b.out • w at h
    have hm (g : S.G) : g ∈ C.H ↔ g • w = w := by
      rw [hw.1, MulAction.mem_stabilizer_iff]
    have h' : (a.out : S.G ⧸ C.H) = b.out := by
      rw [QuotientGroup.eq, hm, mul_smul, ← h, inv_smul_smul]
    simpa only [QuotientGroup.out_eq'] using h'

theorem Seed.range_code (hw : A.Seed w v) : range (code w A) = A.members w := by
  cases A with
  | empty _ => exact Set.eq_empty_iff_forall_notMem.mpr (by rintro p ⟨e, _⟩; exact Empty.elim e)
  | chart C =>
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.out, rfl⟩
    rintro ⟨g, rfl⟩
    let c : S.G ⧸ C.H := g
    have hm (g : S.G) : g ∈ C.H ↔ g • w = w := by
      rw [hw.1, MulAction.mem_stabilizer_iff]
    have h : (c.out : S.G ⧸ C.H) = g := Quotient.out_eq c
    rw [QuotientGroup.eq, hm, mul_smul,
      inv_smul_eq_iff] at h
    exact ⟨c, h.symm⟩

end Occupation

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
