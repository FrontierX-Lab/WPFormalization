import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.PositiveMean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar.Weighted
open Set Filter MeasureTheory WP.External WP.RandomGeometry

lemma weighted_physical_integrable (P : PsiTheory) (g n k : ℕ) (L : ℝ)
    (f : ℝ→ℝ) (hf : Measurable f) (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    IntegrableOn (fun t => f t*(oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t)) (Icc 0 L) := by
  have hp := (physical_product_continuous P g n k).continuousOn.integrableOn_Icc (μ:=volume) (a:=0) (b:=L)
  apply Integrable.mono' (hp.norm.const_mul C)
    (hf.aestronglyMeasurable.mul (physical_product_continuous P g n k).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖f t*(oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t)‖≤
    C*‖oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t‖
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbound t ht)
    (norm_nonneg (oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t))

lemma positive_negative_identity (a : ℝ) : max a 0-max (-a) 0=a := by
  rcases le_total 0 a with h|h
  · rw [max_eq_left h,max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h,max_eq_left (by linarith)]
    ring

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include T MI in
/-- Signed bounded-Borel physical tests: both integrability and the exact
expected weighted count follow from the original positive MI formula. -/
theorem typeSum_signed_mean (hg : 2≤g) (k : ℕ) (hk : 2≤k) (hkn : k≤n)
    (L : ℝ) (f : ℝ→ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    (∫X : G.Moduli g n (fun _ => 0),typeSum H X k L f ∂wpProbability G g n)=
      (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
        ∫t in Icc 0 L,f t*(oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t) := by
  let fp (t : ℝ) := max (f t) 0
  let fn (t : ℝ) := max (-f t) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfn : Measurable fn := hf.neg.max measurable_const
  have hfp0 : ∀t,0≤fp t := fun t => le_max_right _ _
  have hfn0 : ∀t,0≤fn t := fun t => le_max_right _ _
  have hfpb : ∀t∈Icc (0 : ℝ) L,|fp t|≤C := by
    intro t ht
    rw [abs_of_nonneg (hfp0 t)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hbound t ht)
  have hfnb : ∀t∈Icc (0 : ℝ) L,|fn t|≤C := by
    intro t ht
    rw [abs_of_nonneg (hfn0 t)]
    exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hbound t ht)
  have htypep := typeSum_integrable H T MI (n:=n) hg k L fp hfp C hfpb
  have htypen := typeSum_integrable H T MI (n:=n) hg k L fn hfn C hfnb
  have hphysp := weighted_physical_integrable P g n k L fp hfp C hfpb
  have hphysn := weighted_physical_integrable P g n k L fn hfn C hfnb
  have he : (fun X : G.Moduli g n (fun _ => 0) => typeSum H X k L f)=
      fun X => typeSum H X k L fp-typeSum H X k L fn := by
    funext X
    exact typeSum_pos_neg H X k L f
  rw [he,integral_sub htypep htypen,
    typeSum_nonnegative_mean H T MI hg k hk hkn L fp hfp hfp0,
    typeSum_nonnegative_mean H T MI hg k hk hkn L fn hfn hfn0,
    ←mul_sub,←integral_sub hphysp hphysn]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [←sub_mul,show fp t-fn t=f t from positive_negative_identity _]

include T MI in
lemma planarSum_integrable (hg : 2≤g) (L : ℝ) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => planarSum H X L f) (wpProbability G g n) := by
  simp_rw [planarSum_eq_sum]
  exact integrable_finsetSum _ (fun k _ => typeSum_integrable H T MI (n:=n) hg k L f hf C hbound)

include T MI in
/-- The original complete planar weighted curve sum is exactly the finite
same-G physical density integral. All k through n, all labels, and both
signs of the test are retained. No collar restriction is used. -/
theorem planarSum_signed_mean (hg : 2≤g) (L : ℝ) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    (∫X : G.Moduli g n (fun _ => 0),planarSum H X L f ∂wpProbability G g n)=
      ∫t in Icc 0 L,f t*t*planarCutDensity P g n t := by
  simp_rw [planarSum_eq_sum]
  rw [integral_finsetSum _ (fun k _ => typeSum_integrable H T MI (n:=n) hg k L f hf C hbound)]
  calc
    _ = ∑k∈Finset.range (n+1),∫t in Icc 0 L,f t*t*(if 2≤k then
        (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
          oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hks : 2≤k
      · rw [typeSum_signed_mean H T MI hg k hks (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk) L f hf C hbound]
        simp only [ite_eq_left hks]
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall (fun _ => by ring)
      · have hz : ∀X : G.Moduli g n (fun _ => 0),typeSum H X k L f=0 :=
          fun X => typeSum_zero_of_unstable H X k (Or.inl (by omega)) L f
        simp only [hz,integral_zero,ite_eq_right hks,mul_zero]
    _ = _ := by
      unfold planarCutDensity
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum]
      intro k _
      split_ifs with hk
      · simpa only [mul_assoc,mul_left_comm,mul_comm] using
          (weighted_physical_integrable P g n k L f hf C hbound).const_mul
            ((n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ)))
      · simp

end WP.V5.Stage1.PositivePlanar.Weighted
