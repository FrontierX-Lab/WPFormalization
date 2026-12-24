import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.SeparatingKernelUniform

namespace WP.V5.Spectral.CoefficientComposite

/-- The source support/order comparison, including the empty R=q-2=0
expansion. The existing huangOrder equation keeps its canonical owner. -/
theorem convolution_order_budget (q t:ℕ)(L:ℝ)(htq:t<q) :
    huangOrder (q-2) ((t:ℝ)*L) ≤ (⌈L⌉₊+2)*q := by
  have hmul : (t:ℝ)*L ≤ ((t*⌈L⌉₊:ℕ):ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil L) (Nat.cast_nonneg t)
  have hceil : ⌈(t:ℝ)*L⌉₊ ≤ t*⌈L⌉₊ := Nat.ceil_le.mpr hmul
  have htceil : t*⌈L⌉₊ ≤ q*⌈L⌉₊ := Nat.mul_le_mul_right _ htq.le
  have hR : q-2 ≤ q := Nat.sub_le _ _
  have hq : 1 ≤ q := by omega
  unfold huangOrder
  nlinarith
end WP.V5.Spectral.CoefficientComposite
