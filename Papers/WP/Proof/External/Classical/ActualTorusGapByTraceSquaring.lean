import Papers.WP.Proof.Local.GenuineCutModuli.ActualFourBoundaryGapOfLocalLaws
import Papers.WP.Proof.External.Classical.ActualLowSeamMassBounds

/-! Pass from the physical one-holed torus trace equation to the
four-ended trace law by squaring the three traces. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.OneBoundary

open FourCusp FourBoundary

theorem doubledTrace (x : ℝ) :
    physicalCuspTrace (2 * x) = physicalCuspTrace x ^ 2 - 2 := by
  rw [physicalCuspTrace_eq, physicalCuspTrace_eq, show 2 * x / 2 = x / 2 + x / 2 by ring,
    Real.exp_add]
  have h := Real.exp_pos (x / 2)
  field_simp
  ring

theorem doubledFricke (a x y z : ℝ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 - x * y * z = 2 - a) :
    FourBoundary.fricke a 2 2 2 (x ^ 2 - 2) (y ^ 2 - 2) (z ^ 2 - 2) = 0 := by
  unfold FourBoundary.fricke
  linear_combination (x ^ 2 + y ^ 2 + z ^ 2 + a - 2 + x * y * z) * h

theorem doubledExchange (a x y z w : ℝ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 - x * y * z = 2 - a) (h' : z + w = x * y) :
    w ^ 2 - 2 = exchange a 2 2 2 (x ^ 2 - 2) (y ^ 2 - 2) (z ^ 2 - 2) := by
  unfold exchange
  rw [show w = x * y - z by linarith]
  linear_combination 2 * h

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ} {a b c : V}

/-- One-holed torus McShane sum from the local Markoff equations.
The network may be taken on a different (cusped) marked metric. -/
theorem torus_gap_of_markoff (G : TraceNetwork N f) (ht : Triangle N a b c)
    (L : ℝ) (hL : 0 ≤ L) (l : V → ℝ) (pos : ∀ v, 0 < l v)
    (tri : ∀ {z x y}, Triangle N z x y →
      physicalCuspTrace (l x) ^ 2 + physicalCuspTrace (l y) ^ 2 +
        physicalCuspTrace (l z) ^ 2 - physicalCuspTrace (l x) * physicalCuspTrace (l y) *
        physicalCuspTrace (l z) = 2 - physicalCuspTrace L)
    (opp : ∀ {z x y w}, Triangle N z x y → Triangle N w x y → z ≠ w →
      physicalCuspTrace (l z) + physicalCuspTrace (l w) =
        physicalCuspTrace (l x) * physicalCuspTrace (l y)) :
    (∑' v, ENNReal.ofReal (fourMarkedNormalizedGap L 0 (2 * l v))) = 1 := by
  let B : Fin 4 → ℝ := ![L, 0, 0, 0]
  have laws : PhysicalLaws B (fun _ => 0) (fun v => 2 * l v) N := by
    constructor
    · exact fun v => mul_pos (by norm_num) (pos v)
    · intro z x y h
      change FourBoundary.fricke (physicalCuspTrace L) (physicalCuspTrace 0) (physicalCuspTrace 0)
        (physicalCuspTrace 0) _ _ _ = 0
      rw [show physicalCuspTrace 0 = 2 by simp [physicalCuspTrace],
        doubledTrace, doubledTrace, doubledTrace]
      exact doubledFricke _ _ _ _ (tri h)
    · intro z x y w h h' ne
      refine ⟨rfl, ?_⟩
      change _ = exchange (physicalCuspTrace L) (physicalCuspTrace 0) (physicalCuspTrace 0)
        (physicalCuspTrace 0) _ _ _
      rw [show physicalCuspTrace 0 = 2 by simp [physicalCuspTrace],
        doubledTrace, doubledTrace, doubledTrace, doubledTrace]
      exact doubledExchange _ _ _ _ _ (tri h) (opp h h' ne)
  exact physical_gap_tsum G laws hL ht

end WP.V5.GenuineChildCut.OneBoundary
