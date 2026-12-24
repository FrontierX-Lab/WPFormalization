import Papers.WP.Proof.Analysis.Painleve.Borel.ContinuousVolterraOperator
import Papers.WP.Proof.Analysis.Painleve.Borel.WeightedVolterraEstimates

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory
variable {K : Set ℂ} [CompactSpace K]

lemma exponentialLift_norm_le (b : ℝ) (u : C(K,ℂ)) (p : K) :
    ‖exponentialLift b u p‖ ≤ ‖u‖*Real.exp (b*‖(p:ℂ)‖) := by
  change ‖(Real.exp (b*‖(p:ℂ)‖):ℂ)*u p‖≤_
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (u.norm_coe_le_norm p) (Real.exp_nonneg (b*‖(p:ℂ)‖))

lemma extendValue_exponentialLift_norm_le (b : ℝ) (u : C(K,ℂ)) (z : ℂ) :
    ‖extendValue (exponentialLift b u) z‖ ≤ ‖u‖*Real.exp (b*‖z‖) := by
  classical
  by_cases hz : z∈K
  · simpa [extendValue, hz] using exponentialLift_norm_le b u ⟨z,hz⟩
  · simp [extendValue, hz, mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)]

lemma exponentialLift_segment_bound (b : ℝ) (u : C(K,ℂ)) (p : ℂ)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ‖extendValue (exponentialLift b u) ((t:ℂ)*p)‖ ≤ ‖u‖*Real.exp (b*t*‖p‖) := by
  have he := extendValue_exponentialLift_norm_le b u ((t:ℂ)*p)
  simpa only [norm_mul, Complex.norm_of_nonneg ht.1, mul_assoc] using he

lemma exponentialLift_reverse_segment_bound (b : ℝ) (u : C(K,ℂ)) (p : ℂ)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ‖extendValue (exponentialLift b u) ((1-(t:ℂ))*p)‖ ≤
      ‖u‖*Real.exp (b*(1-t)*‖p‖) := by
  have ht1 : 1-t∈Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
    exponentialLift_segment_bound b u p (1-t) ht1

lemma continuousLinearPrimitive_exp_bound (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (b : ℝ) (hb : 0<b) (u : C(K,ℂ)) (p : K) :
    ‖(p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b u) p‖ ≤
      (‖(p:ℂ)‖/b)*‖u‖*Real.exp (b*‖(p:ℂ)‖) := by
  rw [continuousLinearPrimitive_apply_eq_extend]
  exact norm_linearPrimitive_exp_bound _ _ b ‖u‖ hb (norm_nonneg _)
    (exponentialLift_segment_bound b u p)

lemma continuousConvolution_exp_bound (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (b : ℝ) (u v : C(K,ℂ)) (p : K) :
    ‖(p:ℂ)*continuousConvolution hK h0 (exponentialLift b u) (exponentialLift b v) p‖ ≤
      ‖(p:ℂ)‖*(‖u‖*‖v‖*Real.exp (b*‖(p:ℂ)‖)) := by
  rw [continuousConvolution_apply_eq_extend]
  exact norm_segmentConvolution_exp_bound _ _ _ b ‖u‖ ‖v‖ (norm_nonneg _) (norm_nonneg _)
    (exponentialLift_segment_bound b u p) (exponentialLift_reverse_segment_bound b v p)

lemma weightedVolterraOperator_norm_le (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (M R b : ℝ) (hM : 0≤M) (hR : 0≤R) (hb : 0<b)
    (hMb : ∀ p : K, ‖((p:ℂ)^2-1)⁻¹‖≤M)
    (hRb : ∀ p : K, ‖(p:ℂ)‖≤R) (u : C(K,ℂ)) :
    ‖weightedVolterraOperator hK h0 hden b u‖ ≤
      M*(6*(196/1875)/b^3+(R/b)*‖u‖+(R/2)*‖u‖^2) := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  have hforce := norm_cubic_exp_bound (196/1875:ℂ) (p:ℂ) b hb
  norm_num [norm_div] at hforce
  have hlin := continuousLinearPrimitive_exp_bound hK h0 b hb u p
  have hquad := continuousConvolution_exp_bound hK h0 b u u p
  let A := (196/1875:ℂ)*(p:ℂ)^3
  let B := (p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b u) p
  let C := (p:ℂ)*continuousConvolution hK h0 (exponentialLift b u) (exponentialLift b u) p
  have hforceA : ‖A‖≤6*(196/1875)/b^3*Real.exp (b*‖(p:ℂ)‖) := by
    norm_num [A, norm_mul, norm_pow, norm_div]
    exact hforce
  have hsum : ‖A+B+(1/2:ℂ)*C‖ ≤
      (6*(196/1875)/b^3+(‖(p:ℂ)‖/b)*‖u‖+(‖(p:ℂ)‖/2)*‖u‖^2)*
        Real.exp (b*‖(p:ℂ)‖) := by
    calc
      _ ≤ ‖A‖+‖B‖+‖(1/2:ℂ)*C‖ := (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖A‖+‖B‖+(1/2:ℝ)*‖C‖ := by rw [norm_mul]; norm_num
      _ ≤ 6*(196/1875)/b^3*Real.exp (b*‖(p:ℂ)‖)+
          (‖(p:ℂ)‖/b)*‖u‖*Real.exp (b*‖(p:ℂ)‖)+
          (1/2)*(‖(p:ℂ)‖*(‖u‖*‖u‖*Real.exp (b*‖(p:ℂ)‖))) := by
        exact add_le_add (add_le_add hforceA hlin) (mul_le_mul_of_nonneg_left hquad (by norm_num))
      _ = _ := by ring
  have hAB : 0≤6*(196/1875)/b^3+(‖(p:ℂ)‖/b)*‖u‖+(‖(p:ℂ)‖/2)*‖u‖^2 := by positivity
  change ‖(Real.exp (-b*‖(p:ℂ)‖):ℂ)*((p:ℂ)^2-1)⁻¹*(A+B+(1/2:ℂ)*(p:ℂ)*
    continuousConvolution hK h0 (exponentialLift b u) (exponentialLift b u) p)‖≤_
  rw [mul_assoc (1/2:ℂ)]
  change ‖(Real.exp (-b*‖(p:ℂ)‖):ℂ)*((p:ℂ)^2-1)⁻¹*(A+B+(1/2:ℂ)*C)‖≤_
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ (Real.exp (-b*‖(p:ℂ)‖)*M)*
        ((6*(196/1875)/b^3+(‖(p:ℂ)‖/b)*‖u‖+(‖(p:ℂ)‖/2)*‖u‖^2)*
          Real.exp (b*‖(p:ℂ)‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hMb p) (Real.exp_nonneg _)) hsum
        (norm_nonneg _) (by positivity)
    _ = M*(6*(196/1875)/b^3+(‖(p:ℂ)‖/b)*‖u‖+(‖(p:ℂ)‖/2)*‖u‖^2) := by
      rw [neg_mul, Real.exp_neg]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply add_le_add
      · apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hRb p) hb.le) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hRb p) (by norm_num)) (sq_nonneg _)

end WP.Analysis.PainleveBorel
