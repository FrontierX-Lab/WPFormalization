import Papers.WP.Proof.HigherOrder.V5GaussianContourEndpoints

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- The unchanged native J=floor(kappa*h) satisfies its common budget for
every sufficiently large REAL h, not only the genus lattice. -/
lemma gaussian_real_native_budget (B κ : ℝ) (hB : 0 < B) (hκ : 0 < κ) (hκB : κ*B < 1/2) :
    ∃ H : ℝ, 1 < H ∧ ∀ h : ℝ, H ≤ h → B*((⌊κ*h⌋₊:ℝ)+1)/h < 1/2 := by
  let δ : ℝ := 1/2-κ*B
  have hδ : 0 < δ := sub_pos.mpr hκB
  let H : ℝ := B/δ+1
  have hH : 1 < H := by dsimp only [H];linarith only [div_pos hB hδ]
  refine ⟨H,hH,?_⟩
  intro h hhH
  have hh : 0 < h := zero_lt_one.trans (hH.trans_le hhH)
  have hfloor : (⌊κ*h⌋₊:ℝ) ≤ κ*h := Nat.floor_le (mul_nonneg hκ.le hh.le)
  have hfrac : B/h < δ := by
    have hBh : B/δ < h := by dsimp only [H] at hhH;linarith only [hhH]
    have hmul := (div_lt_iff₀ hδ).mp hBh
    exact (div_lt_iff₀ hh).mpr (by simpa only [mul_comm] using hmul)
  calc
    _ ≤ B*(κ*h+1)/h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hfloor]) hB.le) hh.le
    _ = κ*B+B/h := by field_simp
    _ < κ*B+δ := by linarith only [hfrac]
    _ = 1/2 := by dsimp only [δ];ring

end WP.HigherOrder.V5
