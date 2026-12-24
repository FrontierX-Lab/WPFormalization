import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTrinion

/-! Pure marked Chern numbers in the signed-list convention of the intersection interface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open Classical in
/-- Extend top integration by zero outside the stable, nonnegative input range. -/
def geometricPsi (g : ℕ) (d : List ℤ) : ℝ :=
  if h : WP.Stable g d.length ∧ ∀ a ∈ d, 0 ≤ a then
    actualMixed h.1 0 (fun i => (d.get i).toNat)
  else 0

theorem geometricPsi_eq (g : ℕ) (d : List ℤ) (hs : WP.Stable g d.length)
    (hd : ∀ a ∈ d, 0 ≤ a) :
    geometricPsi g d = actualMixed hs 0 (fun i => (d.get i).toNat) :=
  by
    unfold geometricPsi
    split
    · rfl
    next h => exact False.elim (h ⟨hs, hd⟩)

theorem geometricPsi_vanish (g : ℕ) (d : List ℤ)
    (h : ¬ WP.Stable g d.length ∨ (∃ a ∈ d, a < 0) ∨
       d.sum ≠ 3 * (g : ℤ) - 3 + d.length) :
    geometricPsi g d = 0 := by
  unfold geometricPsi
  split
  next hp =>
    apply actual_mixed_support
    intro he
    rcases h with h | ⟨a, ha, hn⟩ | h
    · exact h hp.1
    · exact hn.not_ge (hp.2 a ha)
    · apply h
      have heq : (↑(∑ i, (d.get i).toNat) : ℤ) = d.sum := by
        rw [Nat.cast_sum, ← List.sum_ofFn]
        have e : (fun i => ((d.get i).toNat : ℤ)) = d.get :=
          funext fun i => Int.toNat_of_nonneg (hp.2 _ (d.get_mem i))
        rw [e, List.ofFn_get]
      have hs := hp.1
      unfold WP.Stable at hs
      unfold WP.dimension at he
      omega
  next => rfl

theorem geometricPsi_base_zero : geometricPsi 0 [0, 0, 0] = 1 := by
  rw [geometricPsi_eq _ _ (by decide) (by simp)]
  let d : Fin 3 → ℕ := fun _ => 0
  change mixed (g := 0) (n := 3) (by decide) trinion_valuative 0 d = 1
  rw [trinion_mixed]
  simp [d]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
