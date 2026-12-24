import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.PairMoment
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.FiniteMoment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Topology ENNReal
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.RegularizedHeat.CuspDensePrefix WP.V5.DenseSimple
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A T) (B : SourceBundle A AC.complete_domain)

include B MI in
theorem actual_guarded_pair_fixed_envelope (g : ℕ) (hg : 1≤g)
    (k l : ℕ) (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop,
      Integrable (fun X : G.Moduli g i (fun _ => 0) =>
        typeSum H X k L f*typeSum H X l L f) (wpProbability G g i) ∧
      Integrable (fun X : G.Moduli g i (fun _ => 0) =>
        guardedPairEnvelope H T X L k l f C) (wpProbability G g i) ∧
      (∫X : G.Moduli g i (fun _ => 0),
        typeSum H X k L f*typeSum H X l L f ∂wpProbability G g i) /
        (i : ℝ)^2 ≤
      (∫X : G.Moduli g i (fun _ => 0),
        guardedPairEnvelope H T X L k l f C ∂wpProbability G g i) /
          (i : ℝ)^2) ∧
    Tendsto (fun i => (∫X : G.Moduli g i (fun _ => 0),
      guardedPairEnvelope H T X L k l f C ∂wpProbability G g i) / (i : ℝ)^2)
      atTop (𝓝 (capLimit P k L f*capLimit P l L f)) := by
  by_cases h : 2 ≤ k ∧ 2 ≤ l
  · simpa only [guardedPairEnvelope,ite_eq_left h,capLimit,ite_eq_left h.1,
      ite_eq_left h.2] using
      actual_fixed_pair_envelope H T MI A AC B g hg k l h.1 h.2 L hL f hf hf0
        C hbound
  · have hz : ∀ g n (X : G.Moduli g n (fun _ => 0)),
        typeSum H X k L f*typeSum H X l L f = 0 := by
      intro g n X
      by_cases hk : 2 ≤ k
      · rw [typeSum_zero_of_unstable H X l (Or.inl (by omega)) L f,mul_zero]
      · rw [typeSum_zero_of_unstable H X k (Or.inl (by omega)) L f,zero_mul]
    have hc : capLimit P k L f*capLimit P l L f = 0 := by
      unfold capLimit
      split_ifs <;> simp_all
    simp only [guardedPairEnvelope,ite_eq_right h,hz,hc,integral_zero,zero_div]
    exact ⟨Eventually.of_forall (fun _ =>
      ⟨by simp,by simp,le_rfl⟩),
      tendsto_const_nhds⟩

include B MI in
theorem actual_finite_cap_second_fixed_envelope (g : ℕ) (hg : 1≤g)
    (K : ℕ) (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    ∃U : ℕ → ℝ,
      Tendsto U atTop (𝓝 ((∑k ∈ Finset.range K, capLimit P k L f)^2)) ∧
      (∀ᶠi in atTop,
        Integrable (fun X : G.Moduli g i (fun _ => 0) =>
          (finiteCapStatistic H K L f X)^2) (wpProbability G g i) ∧
        (∫X : G.Moduli g i (fun _ => 0),
          (finiteCapStatistic H K L f X)^2 ∂wpProbability G g i) /
            (i : ℝ)^2 ≤ U i) := by
  let U (i : ℕ) := ∑k ∈ Finset.range K, ∑l ∈ Finset.range K,
    (∫X : G.Moduli g i (fun _ => 0),
      guardedPairEnvelope H T X L k l f C ∂wpProbability G g i) / (i : ℝ)^2
  have hall := fun k l => actual_guarded_pair_fixed_envelope H T MI A AC B g hg
    k l L hL f hf hf0 C hbound
  refine ⟨U,?_,?_⟩
  · have ht := tendsto_finsetSum (Finset.range K) (fun k _ =>
      tendsto_finsetSum (Finset.range K) (fun l _ => (hall k l).2))
    simpa only [U,←Finset.sum_mul_sum,←pow_two] using ht
  · have he : ∀ᶠi in atTop, ∀ k ∈ Finset.range K, ∀ l ∈ Finset.range K,
        Integrable (fun X : G.Moduli g i (fun _ => 0) =>
          typeSum H X k L f*typeSum H X l L f) (wpProbability G g i) ∧
        Integrable (fun X : G.Moduli g i (fun _ => 0) =>
          guardedPairEnvelope H T X L k l f C) (wpProbability G g i) ∧
        (∫X : G.Moduli g i (fun _ => 0),
          typeSum H X k L f*typeSum H X l L f ∂wpProbability G g i) /
          (i : ℝ)^2 ≤
        (∫X : G.Moduli g i (fun _ => 0),
          guardedPairEnvelope H T X L k l f C ∂wpProbability G g i) /
            (i : ℝ)^2 := by
      apply (eventually_all_finset (Finset.range K)).mpr
      intro k _
      exact (eventually_all_finset (Finset.range K)).mpr (fun l _ => (hall k l).1)
    filter_upwards [he] with i hi
    have hint : Integrable (fun X : G.Moduli g i (fun _ => 0) =>
        ∑k ∈ Finset.range K, ∑l ∈ Finset.range K, typeSum H X k L f*typeSum H X l L f)
        (wpProbability G g i) :=
      integrable_finsetSum _ (fun k hk => integrable_finsetSum _
        (fun l hl => (hi k hk l hl).1))
    refine ⟨hint.congr (Eventually.of_forall (fun X =>
      (finiteCapStatistic_squared H X K L f).symm)),?_⟩
    simp_rw [finiteCapStatistic_squared]
    rw [integral_finsetSum _ (fun k hk => integrable_finsetSum _
      (fun l hl => (hi k hk l hl).1)),Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    rw [integral_finsetSum _ (fun l hl => (hi k hk l hl).1),Finset.sum_div]
    exact Finset.sum_le_sum (fun l hl => (hi k hk l hl).2.2)

end WP.V5.PositiveFixedSimple
