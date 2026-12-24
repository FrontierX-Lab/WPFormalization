import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedInterpolation

/-! A finite identity between actual WP measures isolates the closed comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Polynomial Leading

namespace ClosedFibre

variable {g : ℕ} (h : WP.Stable g 0)

local notation "D" => cohomologyData g 1
local notation "B₀" => cohomologyData g 0
local notation "N" => WP.dimension g 0
local notation "α" => (2 * Real.pi ^ 2)

def weight (g i : ℕ) : ℝ := (Lagrange.basis (points g) node i).eval 0 / node i

def pointedTotal (g : ℕ) := ∑ i ∈ points g, weight g i * sample g i

def closedTotal (g : ℕ) := (actualWPModuliMeasure g 0 0 Set.univ).toReal

theorem pointedTotal_eq (g : ℕ) : pointedTotal g = (interpolated g).eval 0 := by
  rw [pointedTotal,interpolated,Lagrange.interpolate_apply,eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,weight]
  ring

include h in
theorem pointedTotal_value (p : MassIdentity) :
    pointedTotal g = (2 * (g : ℝ) - 2) * boundaryValue g 0 0 := by
  rw [pointedTotal_eq,← identification h p,quotient_zero h]

theorem pairing_iff (p : MassIdentity) :
    ClosedPairing ↔ ∀ g : ℕ, 2 ≤ g →
      pointedTotal g = (2 * (g : ℝ) - 2) * closedTotal g := by
  constructor
  · intro z g hg
    have hs : WP.Stable g 0 := by unfold WP.Stable; omega
    rw [pointedTotal_value hs p,closedTotal,z g hg,closed_value g hs]
  intro z g hg
  have hs : WP.Stable g 0 := by unfold WP.Stable; omega
  have hn : 2 * (g : ℝ) - 2 ≠ 0 := by
    have he : 2 ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have he := z g hg
  rw [pointedTotal_value hs p,closed_value g hs] at he
  exact (mul_left_cancel₀ hn he).symm

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
