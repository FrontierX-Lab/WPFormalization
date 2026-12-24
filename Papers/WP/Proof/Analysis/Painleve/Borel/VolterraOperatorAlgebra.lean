import Papers.WP.Proof.Analysis.Painleve.Borel.ContinuousVolterraOperator

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory
variable {K : Set ℂ} [CompactSpace K]

omit [CompactSpace K] in
lemma exponentialLift_sub (b : ℝ) (u v : C(K,ℂ)) :
    exponentialLift b (u-v)=exponentialLift b u-exponentialLift b v := by
  ext p
  simp only [exponentialLift, ContinuousMap.coe_mk, ContinuousMap.sub_apply]
  ring

lemma continuousLinearPrimitive_sub (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (f g : C(K,ℂ)) : continuousLinearPrimitive hK h0 (f-g)=
      continuousLinearPrimitive hK h0 f-continuousLinearPrimitive hK h0 g := by
  ext p
  simp only [ContinuousMap.sub_apply, continuousLinearPrimitive_apply]
  have hi (u : C(K,ℂ)) : IntervalIntegrable
      (fun t : ℝ => (clipUnit t:ℂ)*u (radialPoint hK h0 (t,p))) volume 0 1 :=
    Continuous.intervalIntegrable (by have hc := clipUnit_continuous; fun_prop) _ _
  rw [← intervalIntegral.integral_sub (hi f) (hi g)]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  ring

lemma continuousConvolution_sub_diagonal (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (f g : C(K,ℂ)) :
    continuousConvolution hK h0 f f-continuousConvolution hK h0 g g=
      continuousConvolution hK h0 (f-g) f+continuousConvolution hK h0 g (f-g) := by
  ext p
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, continuousConvolution_apply]
  have hi (u v : C(K,ℂ)) : IntervalIntegrable
      (fun t : ℝ => u (radialPoint hK h0 (t,p))*v (reverseRadialPoint hK h0 (t,p))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hia := hi (f-g) f
  have hib := hi g (f-g)
  simp only [ContinuousMap.sub_apply] at hia hib
  rw [← intervalIntegral.integral_sub (hi f f) (hi g g),
    ← intervalIntegral.integral_add hia hib]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  ring

lemma weightedVolterraOperator_sub_apply (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0) (b : ℝ) (u v : C(K,ℂ)) (p : K) :
    (weightedVolterraOperator hK h0 hden b u-weightedVolterraOperator hK h0 hden b v) p =
      (Real.exp (-b*‖(p:ℂ)‖):ℂ)*((p:ℂ)^2-1)⁻¹ *
        ((p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b (u-v)) p+
          (1/2:ℂ)*(p:ℂ)*(continuousConvolution hK h0 (exponentialLift b (u-v)) (exponentialLift b u) p+
            continuousConvolution hK h0 (exponentialLift b v) (exponentialLift b (u-v)) p)) := by
  have hl := congrArg (fun f : C(K,ℂ) => f p)
    (continuousLinearPrimitive_sub hK h0 (exponentialLift b u) (exponentialLift b v))
  have hq := congrArg (fun f : C(K,ℂ) => f p)
    (continuousConvolution_sub_diagonal hK h0 (exponentialLift b u) (exponentialLift b v))
  simp only [← exponentialLift_sub, ContinuousMap.sub_apply, ContinuousMap.add_apply] at hl hq
  simp only [ContinuousMap.sub_apply, weightedVolterraOperator, ContinuousMap.coe_mk]
  rw [hl, ← hq]
  ring

end WP.Analysis.PainleveBorel
