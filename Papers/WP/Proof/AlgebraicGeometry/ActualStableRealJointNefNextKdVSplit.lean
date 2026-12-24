import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVValue

/-! Genus splitting and the exponential background for two weighted tails. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis.DifferentialPolynomials MvPolynomial

def timeTail (P : PsiTheory) (d : List ℤ) (g : ℕ) (L : List ℤ) : ℝ :=
  doubleWeight d * P.psi g (d ++ L)

theorem time_product_genus (P : PsiTheory) {f q : TimeSeries} {d e : List ℤ}
    (hf : TimeDesc f d) (hq : TimeDesc q e) (g : ℕ) (L : List ℤ)
    (hd : d.sum + e.sum + L.sum = 3 * (g : ℤ) - 6 + d.length + e.length + L.length) :
    labelledCoefficient L (f * q) = ∑ j ∈ Finset.range (g + 1),
      descendantConvolution (timeTail P d j) (timeTail P e (g - j)) L := by
  rw [labelledCoefficient_mul]
  unfold descendantConvolution
  rw [Finset.sum_comm (s := Finset.range (g + 1))]
  apply Finset.sum_congr rfl
  intro I _
  dsimp only
  rw [hf, hq, mul_mul_mul_comm, tauPsi_sum_product g, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [timeTail, psi_eq_tauPsi]
    ring
  have := selected_partition_sum L I
  have := selected_partition_length L I
  simp only [List.sum_append, List.length_append, Nat.cast_add]
  omega

theorem amplitude_as_tail (P : PsiTheory) (d : List ℤ) (g M k : ℕ) :
    finiteBackgroundAmplitude P g d M k (closedBackgroundTime M 0) =
      ∑ j ∈ backgroundVectors (M + 1) M k,
        (∏ i, (closedBackgroundTime M 0 i) ^ (j i) / (j i).factorial) *
          timeTail P d g ((backgroundDegrees j).map Int.ofNat) := by
  rw [finiteBackgroundAmplitude, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold timeTail
  ring

theorem time_product_background (P : PsiTheory) (d e : List ℤ) (g h M : ℕ) :
    (∑ l ∈ backgroundVectors (M + 1) M M,
      descendantConvolution (timeTail P d g) (timeTail P e h)
        ((backgroundDegrees l).map Int.ofNat) *
        ∏ i, (closedBackgroundTime M 0 i) ^ (l i) / (l i).factorial) =
      ∑ k ∈ Finset.range (M + 1),
        finiteBackgroundAmplitude P g d M k (closedBackgroundTime M 0) *
        finiteBackgroundAmplitude P h e M (M - k) (closedBackgroundTime M 0) := by
  simp only [amplitude_as_tail]
  rw [← background_exponential_convolution le_rfl]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm]
  congr 1
  unfold descendantConvolution
  simpa only [List.length_map, mul_assoc] using sum_selected_background l
    (fun x y => timeTail P d g x * timeTail P e h y)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
