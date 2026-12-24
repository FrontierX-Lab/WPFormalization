import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVSplit

/-! The product of two Hessian derivatives specializes to a genus convolution. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

theorem timeValue_mul (P : PsiTheory) {f q : TimeSeries} {d e : List ℤ}
    (hf : TimeDesc f d) (hq : TimeDesc q e)
    (hd : ∀ i ∈ d, 0 ≤ i) (he : ∀ i ∈ e, 0 ≤ i) {g M : ℕ}
    (hm : d.sum + e.sum + (M : ℤ) = 3 * (g : ℤ) - 6 + d.length + e.length) :
    timeValue M (f * q) = ∑ j ∈ Finset.range (g + 1),
      normalized P j (d.map Int.toNat) 0 * normalized P (g - j) (e.map Int.toNat) 0 := by
  let L := fun l : Fin (M + 1) → ℕ => (backgroundDegrees l).map Int.ofNat
  let J := fun l j => descendantConvolution (timeTail P d j) (timeTail P e (g - j)) (L l)
  have hs (l) (hl : l ∈ backgroundVectors (M + 1) M M) :
      labelledCoefficient (L l) (f * q) = ∑ j ∈ Finset.range (g + 1), J l j := by
    apply time_product_genus P hf hq
    have h := background_total l hl
    unfold L
    omega
  unfold timeValue
  calc
    _ = ∑ l ∈ backgroundVectors (M + 1) M M, ∑ j ∈ Finset.range (g + 1),
        J l j * ∏ i, (closedBackgroundTime M 0 i) ^ (l i) / (l i).factorial := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Finset.sum_mul, ← hs l hl]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      unfold J L
      rw [time_product_background, finiteBackgroundAmplitude_convolution_support_closed
        P j (g - j) d e 0 ⟨le_rfl,y₀_pos.le⟩ M M M (by omega) le_rfl (by omega),
        ite_eq_left hd, ite_eq_left he]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
