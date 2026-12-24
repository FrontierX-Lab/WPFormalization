import Papers.WP.Proof.HigherOrder.FixedPathRemainder

/-! Along the actual profile path, one degree power pays for the number of
steps. The marking factor is unchanged. -/

noncomputable section
namespace WP.HigherOrder
open Set PowerSeries Finset

/-- A degree-only bound on the adjacent error propagates to the actual full
profile error with one additional degree power. -/
theorem profile_sharp_remainder_of_path_edges (P : PsiTheory) (g k : ℕ) (hk : 1 ≤ k)
    (d : List ℕ) (hd : 1 ≤ d.length) (hs : Stable g d.length) (Y t C : ℝ)
    (hY : Y ∈ Icc 0 y₀) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hEdge : ∀ i ∈ range d.length, ∀ u ∈ range d[i]!,
      |(profile P g (beforeCoordinate d i (u+1)) Y-profile P g (beforeCoordinate d i u) Y)-
        canonicalAdjacentTruncation P Y k i (beforeCoordinate d i u) t| ≤
        C*(1+((beforeCoordinate d i u).sum:ℝ))^(2*k-1)*t^k) :
    |profile P g d Y-truncationValue (formalProfile P Y d) k t| ≤
      C*(1+(d.sum:ℝ))^(2*k)*t^k := by
  let D := 1+(d.sum:ℝ)
  let R := C*D^(2*k-1)*t^k
  let f (i u : ℕ) :=
    (profile P g (beforeCoordinate d i (u+1)) Y-profile P g (beforeCoordinate d i u) Y)-
      canonicalAdjacentTruncation P Y k i (beforeCoordinate d i u) t
  have hD : 0 ≤ D := by unfold D; positivity
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg hC (pow_nonneg hD _)) (pow_nonneg ht _)
  have hcount : (∑ i ∈ range d.length,(d[i]!:ℝ)) = (d.sum:ℝ) := by
    rw [sum_range_getElem]
    exact (map_list_sum (Nat.castAddMonoidHom ℝ) d).symm
  have hf (i : ℕ) (hi : i ∈ range d.length) (u : ℕ) (hu : u ∈ range d[i]!) :
      |f i u| ≤ R := by
    have hd : ((beforeCoordinate d i u).sum:ℝ) ≤ d.sum := by
      exact_mod_cast beforeCoordinate_sum_le d i u (mem_range.mp hi) (mem_range.mp hu).le
    exact (hEdge i hi u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) hd) _) hC)
      (pow_nonneg ht _))
  rw [actual_profile_remainder_path P g k hk d hd hs Y t hY]
  change |∑ i ∈ range d.length, ∑ u ∈ range d[i]!, f i u| ≤ C*D^(2*k)*t^k
  calc
    _ ≤ ∑ i ∈ range d.length, |∑ u ∈ range d[i]!, f i u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range d.length, ∑ u ∈ range d[i]!, |f i u| :=
      sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ range d.length, ∑ _u ∈ range d[i]!, R :=
      sum_le_sum (fun i hi => sum_le_sum (fun u hu => hf i hi u hu))
    _ = (d.sum:ℝ)*R := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      rw [← sum_mul, hcount]
    _ ≤ D*R := mul_le_mul_of_nonneg_right (by unfold D; linarith) hR
    _ = C*(D^(2*k-1)*D)*t^k := by unfold R; ring
    _ = C*D^((2*k-1)+1)*t^k := by rw [pow_succ]
    _ = _ := by rw [show (2*k-1)+1 = 2*k by omega]

end WP.HigherOrder
