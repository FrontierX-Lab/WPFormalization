import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChildFactors

/-! Actual adapted FN coordinates let us work with the geometric action on raw cut data. -/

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

theorem Parts.assemble_injective (B : Parts D Z) : Injective B.assemble := by
  intro y z h
  have hh := congrArg Prod.snd
    ((MeasurableEquiv.piFinSuccAbove _ B.root).symm.injective
      ((MeasurableEquiv.piCongrLeft _ B.index).injective h))
  change B.children y = B.children z at hh
  funext i
  exact (Z i).F.chart.injective ((coordinateCast (B.genus i) (B.ends i)).injective (congrFun hh i))

namespace Adapted
variable (A : Adapted S V w pr) (x : PositiveLengths r) (B : Parts A.D Z)

def sewn (u : Fixed.twists Z r) := A.chart.symm (x,B.parameters u)

theorem sewn_injective : Injective (A.sewn x B) := by
  intro y z h
  have hh : B.parameters y = B.parameters z := congrArg Prod.snd (A.chart.symm.injective h)
  have h₁ := congrArg Prod.fst hh
  have h₂ := congrArg Prod.snd hh
  exact Prod.ext h₁ (B.assemble_injective h₂)

theorem read_sewn (u : Fixed.twists Z r) :
    A.read (A.sewn x B u) = (x,B.parameters u) := by
  rw [sewn,← show (A.chart : S.X → _) = A.read from A.chart_exists.choose_spec.1]
  exact A.chart.apply_symm_apply _

theorem eq_sewn {y : S.X} {u : Fixed.twists Z r} :
    A.sewn x B u = y ↔ A.read y = (x,B.parameters u) := by
  rw [sewn,← show (A.chart : S.X → _) = A.read from A.chart_exists.choose_spec.1]
  exact (A.chart.symm_apply_eq).trans eq_comm

local notation "H" => MulAction.stabilizer S.G w
local notation "Φ" => (fun (a : H) (t : Fin r → ℝ) y => A.read (a • A.sewn x B (t,y)))

structure Sewing where
  restrict : H →* groups Z
  onto : Surjective restrict
  child : ∀ (a : H) y, ((Φ) a 0 y).2.2 = B.assemble (restrict a • y)
  twist : ∀ (a : H) (t : Fin r → ℝ) y,
    (Φ) a t y = (x,((Φ) a 0 y).2.1 + t, ((Φ) a 0 y).2.2)
  kernel : ∀ (a : H), restrict a = 1 → ∃ n, ∀ y,
    ((Φ) a 0 y).2.1 = physicalTwistPeriodVector x n
  dehn : ∀ i : Fin r, ∃ a : H, restrict a = 1 ∧ ∀ y,
    ((Φ) a 0 y).2.1 = physicalTwistPeriodVector x (Pi.single i 1)

def Sewing.cutting (K : A.Sewing x B) : Cutting (S := S) H Z x (A.sewn x B) where
  restriction := K.restrict
  onto := K.onto
  injective := A.sewn_injective x B
  children a y := by
    refine ⟨((Φ) a 0 y).2.1,(A.eq_sewn x B).mpr ?_⟩
    have h := K.twist a 0 y
    rw [add_zero,K.child] at h
    exact h
  commute a s t y z h := by
    have hh := (A.eq_sewn x B).mp h
    apply (A.eq_sewn x B).mpr
    have he := K.twist a t y
    simp only [hh] at he
    exact he
  periodic a ha := by
    obtain ⟨n,hn⟩ := K.kernel a ha
    refine ⟨n,fun y => (A.eq_sewn x B).mpr ?_⟩
    have h := K.twist a 0 y
    rw [add_zero,K.child,ha,one_smul,hn] at h
    exact h
  dehn i := by
    obtain ⟨a,ha,hn⟩ := K.dehn i
    refine ⟨a,ha,fun y => (A.eq_sewn x B).mpr ?_⟩
    have h := K.twist a 0 y
    rw [add_zero,K.child,ha,one_smul,hn] at h
    exact h

end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
