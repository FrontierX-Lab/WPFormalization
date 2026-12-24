import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNeckGenerator

/-! An exact topological kernel gives the full physical period lattice. -/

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


namespace Adapted

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}
local notation "H" => MulAction.stabilizer S.G w
variable (A : Adapted S V w pr)

def integral : Subgroup (H) where
  carrier := {u | ∃ n : Fin r → ℤ, ∀ y, A.read (u • y) =
    shift (physicalTwistPeriodVector (A.read y).1 n) (A.read y)}
  one_mem' := by
    refine ⟨0,fun y => ?_⟩
    have hz : physicalTwistPeriodVector (A.read y).1 0 = 0 := by
      ext
      simp [physicalTwistPeriodVector]
    rw [one_smul,hz]
    simp [shift]
  mul_mem' := by
    rintro u v ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨m+n,fun y => ?_⟩
    rw [mul_smul,hn,A.lengths_fixed,hm,Cutting.period_add]
    simp only [shift,add_assoc]
  inv_mem' := by
    rintro u ⟨n,hn⟩
    refine ⟨-n,fun y => ?_⟩
    have h := hn (u⁻¹ • y)
    rw [smul_inv_smul,A.lengths_fixed] at h
    conv_rhs =>
      arg 2
      rw [h]
    simp [shift,Cutting.period_neg]

namespace Rim

variable {A} (C : A.Rim)

theorem generated : Subgroup.closure C.generators ≤ A.integral := by
  rw [Subgroup.closure_le]
  rintro u ⟨j,m,h⟩
  exact ⟨_,C.read_native h⟩

theorem basic (j : Fin r) : ∃ u ∈ C.generators, ∀ y,
    A.read (u • y) = shift (physicalTwistPeriodVector (A.read y).1 (Pi.single j 1)) (A.read y) := by
  obtain ⟨u,hu⟩ := (C.shore j).generator (direction A j)
  refine ⟨u,⟨j,_,hu⟩,fun y => ?_⟩
  rw [C.read_native hu,sq_direction]

end Rim
end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
