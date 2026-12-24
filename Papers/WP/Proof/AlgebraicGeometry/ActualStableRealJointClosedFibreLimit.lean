import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointClosedMovingPoint

/-! Continue strictly positive measure samples in the squared length variable. -/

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

def extension (g : ℕ) (z : ℝ) : ℝ :=
  ((α) + z / 2) * (interpolated g).eval ((α) + z / 2)

include h in
theorem extension_positive (p : MassIdentity) (x : ℝ) (hx : 0 < x) :
    extension g (x ^ 2) =
      (actualWPModuliMeasure g 1 (fun _ => x) Set.univ).toReal := by
  rw [extension,← identification h p,mul_comm,recover h]
  exact (pointed h (fun _ => x)).trans
    (p g 1 (by decide) (Collision.stable_succ h) (fun _ => x) (fun _ => hx)).symm

theorem extension_zero (g : ℕ) : extension g (-(2 * Real.pi) ^ 2) = 0 := by
  rw [extension,show (α) + -(2 * Real.pi) ^ 2 / 2 = 0 by ring,zero_mul]

theorem collapse_limit (g : ℕ) :
    Tendsto (fun ε => extension g (-(2 * Real.pi - ε) ^ 2) / ε) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * pointedTotal g)) := by
  let F (ε : ℝ) := (2 * Real.pi - ε / 2) *
    (interpolated g).eval ((α) + -(2 * Real.pi - ε) ^ 2 / 2)
  have hc : Continuous F := by
    unfold F
    fun_prop
  have he : F 0 = 2 * Real.pi * pointedTotal g := by
    unfold F
    rw [zero_div,sub_zero,show (α) + -(2 * Real.pi) ^ 2 / 2 = 0 by ring,
      pointedTotal_eq]
  rw [← he]
  refine (hc.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : ε ≠ 0 := (show 0 < ε from hε).ne'
  rw [extension,eq_div_iff hp]
  unfold F
  ring



theorem closed_iff (p : MassIdentity) :
    ClosedPairing ↔ ∀ (g : ℕ) (h : WP.Stable g 0),
      Tendsto (fun ε => extension g (-(2 * Real.pi - ε) ^ 2) / ε)
        (𝓝[>] 0) (𝓝 (movingPoint h)) := by
  rw [pairing_iff p]
  constructor
  · intro w g h
    have hg : 2 ≤ g := by unfold WP.Stable at h; omega
    rw [movingPoint_value,← w g hg]
    exact collapse_limit g
  intro k g hg
  have hs : WP.Stable g 0 := by unfold WP.Stable; omega
  have eq := tendsto_nhds_unique (collapse_limit g) (k g hs)
  rw [movingPoint_value] at eq
  exact mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) eq

end ClosedFibre
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
