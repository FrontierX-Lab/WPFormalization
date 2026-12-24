import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraOperatorBounds
import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraOperatorAlgebra

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set
variable {K : Set ℂ} [CompactSpace K]

lemma weightedVolterraOperator_sub_norm_le (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (M R b : ℝ) (hM : 0≤M) (hR : 0≤R) (hb : 0<b)
    (hMb : ∀ p : K, ‖((p:ℂ)^2-1)⁻¹‖≤M)
    (hRb : ∀ p : K, ‖(p:ℂ)‖≤R) (u v : C(K,ℂ)) :
    ‖weightedVolterraOperator hK h0 hden b u-weightedVolterraOperator hK h0 hden b v‖ ≤
      M*(R/b+(R/2)*(‖u‖+‖v‖))*‖u-v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  let A := (p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b (u-v)) p
  let B := (p:ℂ)*continuousConvolution hK h0 (exponentialLift b (u-v)) (exponentialLift b u) p
  let C := (p:ℂ)*continuousConvolution hK h0 (exponentialLift b v) (exponentialLift b (u-v)) p
  have hlin := continuousLinearPrimitive_exp_bound hK h0 b hb (u-v) p
  have hq1 := continuousConvolution_exp_bound hK h0 b (u-v) u p
  have hq2 := continuousConvolution_exp_bound hK h0 b v (u-v) p
  have hsum : ‖A+(1/2:ℂ)*(B+C)‖ ≤
      (‖(p:ℂ)‖/b+(‖(p:ℂ)‖/2)*(‖u‖+‖v‖))*‖u-v‖*Real.exp (b*‖(p:ℂ)‖) := by
    calc
      _ ≤ ‖A‖+‖(1/2:ℂ)*(B+C)‖ := norm_add_le _ _
      _ = ‖A‖+(1/2:ℝ)*‖B+C‖ := by rw [norm_mul]; norm_num
      _ ≤ ‖A‖+(1/2)*(‖B‖+‖C‖) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
      _ ≤ (‖(p:ℂ)‖/b)*‖u-v‖*Real.exp (b*‖(p:ℂ)‖)+
          (1/2)*(‖(p:ℂ)‖*(‖u-v‖*‖u‖*Real.exp (b*‖(p:ℂ)‖))+
            ‖(p:ℂ)‖*(‖v‖*‖u-v‖*Real.exp (b*‖(p:ℂ)‖))) :=
        add_le_add hlin (mul_le_mul_of_nonneg_left (add_le_add hq1 hq2) (by norm_num))
      _ = _ := by ring
  rw [weightedVolterraOperator_sub_apply]
  have he : (p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b (u-v)) p+
      (1/2:ℂ)*(p:ℂ)*(continuousConvolution hK h0 (exponentialLift b (u-v)) (exponentialLift b u) p+
        continuousConvolution hK h0 (exponentialLift b v) (exponentialLift b (u-v)) p)=
      A+(1/2:ℂ)*(B+C) := by dsimp [A,B,C]; ring
  rw [he, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ (Real.exp (-b*‖(p:ℂ)‖)*M)*
        ((‖(p:ℂ)‖/b+(‖(p:ℂ)‖/2)*(‖u‖+‖v‖))*‖u-v‖*Real.exp (b*‖(p:ℂ)‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hMb p) (Real.exp_nonneg _)) hsum
        (norm_nonneg _) (by positivity)
    _ = M*(‖(p:ℂ)‖/b+(‖(p:ℂ)‖/2)*(‖u‖+‖v‖))*‖u-v‖ := by
      rw [neg_mul, Real.exp_neg]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hM
      exact add_le_add (div_le_div_of_nonneg_right (hRb p) hb.le)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hRb p) (by norm_num)) (by positivity))

end WP.Analysis.PainleveBorel
