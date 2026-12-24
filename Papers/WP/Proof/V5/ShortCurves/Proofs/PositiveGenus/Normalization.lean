import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingVolumeSum
import Papers.WP.Proof.Statements.MarkedExtensions

/-! Exact normalization of the actual two-positive-genus separating series.
The original a*r^2 factor is retained before applying any asymptotic bound. -/

noncomputable section
namespace WP.V5.Stage1.ShortPositiveGenus
open Set
open scoped BigOperators

lemma W_one_eq (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g)
    (Y : ℝ) (hY : Y ∈ Ico (0 : ℝ) y₀) :
    W P g 1 Y = (4 : ℝ)^g *
      (a Y^(complexity g 1) * r Y^(dimension g 1) * markedF P g 1 (XR Y)) := by
  have hs : Stable g 1 := by unfold Stable; omega
  rw [W, normalized, ite_eq_right (ne_of_lt hY.2)]
  simp only [List.length_replicate, deficit, List.sum_replicate,
    nsmul_zero, Nat.sub_zero, string_flow_proof P g 1 hs Y hY]

lemma positive_genus_W_term (P : PsiTheory) (g i : ℕ) (hg : 2 ≤ g)
    (hi : 1 ≤ i) (hig : i < g) (Y : ℝ) (hY : Y ∈ Ico (0 : ℝ) y₀) :
    a Y * r Y^2 * (W P i 1 Y * W P (g-i) 1 Y / W P g 1 Y) =
      markedF P i 1 (XR Y) * markedF P (g-i) 1 (XR Y) /
        markedF P g 1 (XR Y) := by
  have hA : a Y^(complexity i 1) * a Y^(complexity (g-i) 1) * a Y =
      a Y^(complexity g 1) := by
    rw [← pow_add, ← pow_succ]
    congr 1
    unfold complexity
    omega
  have hR : r Y^(dimension i 1) * r Y^(dimension (g-i) 1) * r Y^2 =
      r Y^(dimension g 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    unfold dimension
    omega
  have h4 : (4 : ℝ)^i * (4 : ℝ)^(g-i) = (4 : ℝ)^g := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have ha := (a_pos Y hY).ne'
  have hr := (r_pos Y hY).ne'
  have hf := (markedF_pos_parameter P g 1 (by omega)
    (by unfold Stable; omega) Y hY).ne'
  rw [W_one_eq P i hi Y hY, W_one_eq P (g-i) (by omega) Y hY,
    W_one_eq P g (by omega) Y hY, ← hA, ← hR, ← h4]
  field_simp

lemma positive_genus_separatingS_eq (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (Y : ℝ) :
    separatingS P g 1 Y =
      (∑ i ∈ Finset.range (g-1), W P (i+1) 1 Y * W P (g-(i+1)) 1 Y) /
        W P g 1 Y := by
  let f : ℕ → ℝ := fun i => W P i 1 Y * W P (g-i) 1 Y
  have hgg : g-1+1 = g := by omega
  have hz : W P 0 1 Y = 0 := W_unstable P 0 1 (by norm_num [Stable]) Y
  have ht := Finset.sum_range_succ (fun j => f (j+1)) (g-1)
  rw [hgg] at ht
  have he := Finset.sum_range_succ' f g
  rw [ht] at he
  have hf0 : f 0 = 0 := by simp only [f, hz, zero_mul]
  have hfg : f g = 0 := by simp only [f, Nat.sub_self, hz, mul_zero]
  rw [hf0, hfg, add_zero, add_zero] at he
  simpa only [separatingS, Finset.sum_range_one, Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, Nat.zero_add, Nat.sub_zero, one_mul, f] using
      congrArg (fun t : ℝ => t / W P g 1 Y) he

lemma primitive_series_ofReal (P : PsiTheory) (g : ℕ) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    (RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re =
      ∑ i ∈ Finset.range (g-1),
        markedF P (i+1) 1 x * markedF P (g-(i+1)) 1 x := by
  have hr (j : ℕ) : (iteratedDeriv 1 (Phi P j) (x : ℂ)).im = 0 :=
    PositiveConvolution.Phi_iteratedDeriv_real P j 1 x
      (by simpa only [abs_of_nonneg hx.1] using hx.2)
  change Complex.reAddGroupHom (∑ i ∈ Finset.range (g-1),
    RandomGeometry.primitiveSeparatingTerm P g i (x : ℂ)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  change (RandomGeometry.primitiveSeparatingTerm P g i (x : ℂ)).re = _
  simp only [RandomGeometry.primitiveSeparatingTerm,
    Complex.mul_re, hr, mul_zero, sub_zero, markedF]

lemma primitive_series_ratio_eq (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (Y : ℝ) (hY : Y ∈ Ico (0 : ℝ) y₀) :
    (RandomGeometry.primitiveSeparatingSeries P g (XR Y : ℂ)).re /
        markedF P g 1 (XR Y) = a Y * r Y^2 * separatingS P g 1 Y := by
  have hx : XR Y ∈ Ico (0 : ℝ) xCritical :=
    ⟨XR_nonneg_interior Y hY, XR_strictMonoOn hY.2.le (by simp) hY.2⟩
  rw [primitive_series_ofReal P g (XR Y) hx, positive_genus_separatingS_eq P g hg Y]
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi =>
    (positive_genus_W_term P g (i+1) hg (by omega)
      (by have := Finset.mem_range.mp hi; omega) Y hY).symm)

end WP.V5.Stage1.ShortPositiveGenus
