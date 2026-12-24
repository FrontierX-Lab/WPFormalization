import Papers.WP.Proof.Analysis.Painleve.Borel.RefinedVolterraBounds

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set
variable {K : Set ℂ} [CompactSpace K]

lemma weightedVolterraOperator_refined_sub_norm_le (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (B b : ℝ) (hB : 0≤B) (hb : 0<b)
    (hBb : ∀ p : K, ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B) (u v : C(K,ℂ)) :
    ‖weightedVolterraOperator hK h0 hden b u-weightedVolterraOperator hK h0 hden b v‖ ≤
      B*(1/b+(‖u‖+‖v‖)/2)*‖u-v‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro p
  let A := (p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b (u-v)) p
  let Q1 := (p:ℂ)*continuousConvolution hK h0 (exponentialLift b (u-v)) (exponentialLift b u) p
  let Q2 := (p:ℂ)*continuousConvolution hK h0 (exponentialLift b v) (exponentialLift b (u-v)) p
  have hlin := continuousLinearPrimitive_exp_bound hK h0 b hb (u-v) p
  have hq1 := continuousConvolution_exp_bound hK h0 b (u-v) u p
  have hq2 := continuousConvolution_exp_bound hK h0 b v (u-v) p
  have hsum : ‖A+(1/2:ℂ)*(Q1+Q2)‖ ≤
      (‖(p:ℂ)‖/b+(‖(p:ℂ)‖/2)*(‖u‖+‖v‖))*‖u-v‖*Real.exp (b*‖(p:ℂ)‖) := by
    calc
      _ ≤ ‖A‖+‖(1/2:ℂ)*(Q1+Q2)‖ := norm_add_le _ _
      _ = ‖A‖+(1/2:ℝ)*‖Q1+Q2‖ := by rw [norm_mul]; norm_num
      _ ≤ ‖A‖+(1/2)*(‖Q1‖+‖Q2‖) := add_le_add le_rfl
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
      A+(1/2:ℂ)*(Q1+Q2) := by dsimp [A,Q1,Q2]; ring
  rw [he, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ (Real.exp (-b*‖(p:ℂ)‖)*‖((p:ℂ)^2-1)⁻¹‖)*
        ((‖(p:ℂ)‖/b+(‖(p:ℂ)‖/2)*(‖u‖+‖v‖))*‖u-v‖*Real.exp (b*‖(p:ℂ)‖)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.exp (-b*‖(p:ℂ)‖)*(‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖)*
        ((1/b+(‖u‖+‖v‖)/2)*‖u-v‖*Real.exp (b*‖(p:ℂ)‖)) := by ring
    _ ≤ Real.exp (-b*‖(p:ℂ)‖)*B*
        ((1/b+(‖u‖+‖v‖)/2)*‖u-v‖*Real.exp (b*‖(p:ℂ)‖)) := by
      gcongr
      exact hBb p
    _ = _ := by rw [neg_mul, Real.exp_neg]; field_simp

end WP.Analysis.PainleveBorel
