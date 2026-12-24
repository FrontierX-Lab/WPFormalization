import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.PathSumDefinitions
import Papers.WP.Proof.HigherOrder.V5KernelLabelMetadata
import Papers.WP.Proof.HigherOrder.V5SingleWeightShift

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma node_linear_count_le_three_pow (r : ℕ) : 2*(r:ℝ)+1 ≤ (3:ℝ)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

lemma path_small_component_label_count (C : ℝ) (hC : 0 ≤ C) (p r s : ℕ)
    (hr : 2 ≤ r) (hs : s ≤ r) :
    C^r*(Nat.choose (p-1) s:ℝ)*(2*(r:ℝ)+1)*Real.Gamma ((r-1:ℕ):ℝ) ≤
      (3*C)^r*((p+r:ℕ):ℝ)^r := by
  have hΓ : 0 ≤ Real.Gamma ((r-1:ℕ):ℝ) := Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _)
  have hc := choose_gamma_le_add_pow (p-1) r s (by omega) hs
  have hc' : (Nat.choose (p-1) s:ℝ)*Real.Gamma ((r-1:ℕ):ℝ) ≤ ((p+r:ℕ):ℝ)^r := by
    calc
      _ ≤ (Nat.choose (p-1) s:ℝ)*Real.Gamma (r:ℝ) :=
        mul_le_mul_of_nonneg_left (Gamma_nat_sub_one_le r hr) (Nat.cast_nonneg _)
      _ ≤ (((p-1)+r:ℕ):ℝ)^r := hc
      _ ≤ _ := by gcongr;exact_mod_cast (show p-1 ≤ p by omega)
  calc
    _ = C^r*((Nat.choose (p-1) s:ℝ)*Real.Gamma ((r-1:ℕ):ℝ))*(2*(r:ℝ)+1) := by ring
    _ ≤ C^r*((p+r:ℕ):ℝ)^r*(3:ℝ)^r := by gcongr;exact node_linear_count_le_three_pow r
    _ = _ := by rw [mul_pow];ring

lemma bounded_component_dimension_geometry (g s r : ℕ) (hr : r = 2*g+s) (hr2 : 2 ≤ r) :
    complexity g (s+1) = r-1 ∧ (dimension g (s+1):ℝ) = (g:ℝ)+r-2 ∧
      (dimension g (s+1):ℝ) ≤ 3*(r:ℝ)/2-2 := by
  have he : complexity g (s+1) = r-1 := by unfold complexity;omega
  have hdim : dimension g (s+1) = g+r-2 := by unfold dimension;omega
  refine ⟨he,?_,?_⟩
  · rw [hdim,Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [hdim,Nat.cast_sub (by omega)]
    push_cast
    have hrR : (r:ℝ) = 2*(g:ℝ)+s := by exact_mod_cast hr
    nlinarith [Nat.cast_nonneg (α := ℝ) s]

lemma bounded_node_degrees_count (g s r : ℕ) (hr : r = 2*g+s) (tail : List ℕ)
    (htail : tail.length = s) : (boundedNodeDegrees g tail).card ≤ 2*r+1 := by
  apply (Finset.card_filter_le _ _).trans
  simp only [Finset.card_range]
  have he : dimension g (tail.length+1) ≤ 2*r := by
    rw [htail]
    unfold dimension
    omega
  omega

lemma bounded_node_excess_zero (P : PsiTheory) (g : ℕ) (tail : List ℕ) (node : ℕ)
    (hdegree : dimension g (tail.length+1) < node+tail.sum) (z : ℂ) :
    WP.Analysis.complexSmallW P kernelReferenceRoot g (node::tail) z = 0 := by
  unfold WP.Analysis.complexSmallW
  rw [WP.Analysis.complexNormalized_excess P kernelReferenceRoot g (node::tail)
    (by simpa only [List.sum_cons,List.length_cons] using hdegree) z,mul_zero]

lemma bounded_component_gamma_path_bound (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax C : ℝ)
    (hk : PolynomialKernelControl P Ω ρ C0 Amax) (hC : 1 ≤ C) (hC0 : C0 ≤ C)
    (g s r : ℕ) (hr : r = 2*g+s) (hr2 : 2 ≤ r) (hs : Stable g (s+1))
    (tail : List ℕ) (htail : tail.length = s) (node : ℕ) (z : ℂ) (hz : z ∈ Ω) :
    ‖WP.Analysis.complexSmallW P kernelReferenceRoot g (node::tail) z‖ ≤
      C^r*Real.Gamma ((r-1:ℕ):ℝ) := by
  have hdim := (bounded_component_dimension_geometry g s r hr hr2).1
  have he : complexity g (node::tail).length = r-1 := by simpa only [List.length_cons,htail] using hdim
  have hstable : Stable g (node::tail).length := by simpa only [List.length_cons,htail] using hs
  have hb := hk.2.2.2.2.2.2.2.2.2.2.2 g (node::tail) hstable z hz
  rw [he] at hb
  have hC0pos : 0 ≤ C0 := hk.2.2.2.2.2.1.le
  have hCpos : 0 ≤ C := zero_le_one.trans hC
  calc
    _ ≤ C0^(r-1)*Real.Gamma ((r-1:ℕ):ℝ) := hb
    _ ≤ C^(r-1)*Real.Gamma ((r-1:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0pos hC0 _) (Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by omega))
      (Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _))

end WP.HigherOrder.V5
