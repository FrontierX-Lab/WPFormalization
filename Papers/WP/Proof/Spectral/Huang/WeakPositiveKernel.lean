import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreIntegrable
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant
import Papers.WP.Proof.Spectral.Huang.IntegratedPatternCutoff

/-! A strictly positive ambient kernel on every open pattern orthant. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.RecordsProof
open WP WP.External RetainedProof MeasureTheory Finset
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation
open WP.V5.Local.BorderedSource

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)

private theorem boundary_positive (g n : ℕ) (hs : Stable g n) (hn : 1 ≤ n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 < wpVolume G g n x := by
  have hp := actual_cusp_volume_positive P G g n hs hn
  have hh := (geometric_boundary_majorant_nonempty P G g n hs hn x hx).1
  exact hp.trans_le (by simpa only [one_mul] using (le_div_iff₀ hp).mp hh)

private theorem boundary_weight_positive {g n h a k : ℕ} (p : CarrierPattern k)
    (hs : Stable h (a + k)) (hk : 1 ≤ k) (hg : 3 ≤ g) (hn : 1 ≤ n)
    (q : ComplementaryAllocation p g n h a) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) :
    0 < labeledBoundaryWeight G q x := by
  have hc := actual_cusp_volume_positive P G g n (by unfold Stable; omega) hn
  unfold labeledBoundaryWeight
  refine div_pos (mul_pos ?_ (mul_pos ?_ ?_)) hc
  · refine div_pos (by positivity) (mul_pos (by positivity) ?_)
    exact Nat.cast_pos.mpr (Finset.prod_pos fun j _ => Nat.factorial_pos _)
  · exact boundary_positive G h _ hs (by omega) _ (carrier_lengths_nonnegative a x hx)
  · apply Finset.prod_pos
    intro b _
    have hb := card_pos.mpr (p.block_nonempty b)
    have hq := q.property.2.2 b
    refine boundary_positive G _ _ ?_ (by omega) _ ?_
    · unfold Stable ComplementaryAllocation.genus ComplementaryAllocation.cusps
      omega
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [complementaryBoundaryLengths]
      · simpa [complementaryBoundaryLengths] using (hx (b.val.orderEmbOfFin rfl j)).le

theorem positive_kernel_witness {h a k : ℕ} (p : CarrierPattern k)
    (hs : Stable h (a + k)) (hk : 1 ≤ k) :
    ∃ g n : ℕ, 3 ≤ g ∧ carrierComplexity h a k + 2 < 2 * g + n ∧
      ∀ y : p.Edge → ℝ, (∀ e, 0 < y e) →
        0 < actualCarrierKernel G p g n h a (p.slotLengths y) := by
  classical
  let b := p.blocks.card
  let g := b * (k + 3) + h + k - p.pairs.card
  let n := b + a
  have hb : 1 ≤ b := card_pos.mpr p.blocks_nonempty
  have hn : 1 ≤ n := by unfold n; omega
  have hb' : k + 3 ≤ b * (k + 3) := Nat.le_mul_of_pos_left _ hb
  have hp := p.edge_count_le
  have hg : 3 ≤ g := by unfold g; omega
  let q : ComplementaryAllocation p g n h a :=
    ⟨(fun _ => k + 4, fun _ => 1), by
      refine ⟨?_, ?_, ?_⟩
      · simp [n, b, CarrierPattern.Block]
      · have he : b * (k + 4) = b * (k + 3) + b := by ring
        simp only [Finset.sum_const, card_univ, CarrierPattern.Block, Fintype.card_coe,
          smul_eq_mul]
        change b * (k + 4) + h + k = g + p.pairs.card + b
        unfold g
        omega
      · intro B; dsimp; omega⟩
  refine ⟨g, n, hg, by unfold carrierComplexity g n; omega, ?_⟩
  intro y hy
  have hj : 0 < p.jacobian (p.slotLengths y) := by
    rw [CarrierPattern.jacobian_slotLengths]
    exact Finset.prod_pos fun e _ => hy e
  unfold actualCarrierKernel
  exact sum_pos (fun r _ => mul_pos hj (boundary_weight_positive G p hs hk hg hn r _
    (p.slotLengths_positive y hy))) ⟨q, mem_univ _⟩

end WP.V5.Spectral.RecordsProof
