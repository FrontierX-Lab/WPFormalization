import Papers.WP.Proof.Spectral.Huang.WeakCarrierAxis
import Papers.WP.Proof.Spectral.Huang.WeakCarrierDouble

/-! A uniform primitive count directly on surfaces with geodesic boundary. -/

noncomputable section
set_option autoImplicit false
universe u v

namespace WP.Critical.PrimitivePacking
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Spectral.RecordsProof

/-- The constant is chosen before the metric and the realization of its boundary.
No doubling datum is needed on the input surface. -/
theorem actual_bounded_primitive_count (K L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : BorderedGeometry.{u, v}, BoundaryRealization B →
      (B.negativeEuler : ℝ) ≤ K → ((B.curves.short L).card : ℝ) ≤ C := by
  let N : ℕ → ℕ := fun j => primitiveCountBound (4 * Real.pi * (j : ℝ)) L
  let M := ∑ j ∈ Finset.range (⌈K⌉₊ + 1), N j
  refine ⟨(M : ℝ) + 1, by positivity, ?_⟩
  intro B R hK
  by_cases ho : (interior B.surface.domain).Nonempty
  · have hb : B.negativeEuler ≤ ⌈K⌉₊ := by
      exact_mod_cast hK.trans (Nat.le_ceil K)
    have hj : B.negativeEuler ∈ Finset.range (⌈K⌉₊ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hb)
    have hM : N B.negativeEuler ≤ M :=
      Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hj
    have hc : (B.curves.short L).card ≤ M := (weak_interior_short_card B R ho L).trans hM
    exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right zero_le_one)
  · have hc : ((B.curves.short L).card : ℝ) ≤ 1 := by
      exact_mod_cast weak_empty_short_card B ho L
    exact hc.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

end WP.Critical.PrimitivePacking
