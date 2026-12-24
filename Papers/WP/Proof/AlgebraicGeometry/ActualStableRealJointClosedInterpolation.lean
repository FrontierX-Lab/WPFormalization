import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedQuotient

/-! The closed integral is determined by 3g−2 strictly positive one-boundary samples. -/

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

def length (i : ℕ) : ℝ := Real.sqrt (2 * ((i : ℝ) + 1))

def node (i : ℕ) : ℝ := (α) + (i + 1 : ℝ)

def points (g : ℕ) := Finset.range (WP.dimension g 0 + 1)

def sample (g : ℕ) (i : ℕ) : ℝ :=
  (actualWPModuliMeasure g 1 (fun _ => length i) Set.univ).toReal

def interpolated (g : ℕ) : ℝ[X] :=
  Lagrange.interpolate (points g) node (fun i => sample g i / node i)

theorem length_pos (i : ℕ) : 0 < length i := by
  unfold length
  positivity

theorem node_eq (i : ℕ) : node i = (α) + length i ^ 2 / 2 := by
  rw [node,length,Real.sq_sqrt (by positivity)]
  ring

theorem node_injective : Function.Injective node := by
  intro i j h
  exact Nat.cast_injective (add_right_cancel (add_left_cancel h))

include h in
theorem interpolation (v : ∀ i ∈ points g, sample g i =
    boundaryValue g 1 (fun _ => length i)) : quotient g = interpolated g := by
  apply Lagrange.eq_interpolate_of_eval_eq _ node_injective.injOn
  · rw [points,Finset.card_range]
    exact degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (quotient_degree h)))
  intro i hi
  rw [node_eq,v i hi]
  exact quotient_pointed h (fun _ => length i)

include h in
theorem identification (p : MassIdentity) : quotient g = interpolated g :=
  interpolation h fun i _ =>
    p g 1 (by decide) (Collision.stable_succ h) (fun _ => length i) (fun _ => length_pos i)

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
