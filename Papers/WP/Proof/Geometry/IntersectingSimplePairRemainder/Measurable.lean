import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Bounds

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology ENNReal
universe u v w z
namespace WP.V5.Stage1.IntersectingPairs
open Set Filter MeasureTheory WP.External
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

lemma selectedSum_ofReal_toReal (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (select : Pair H X L→Prop) (F : (Fin 2→ℝ)→ℝ) (hF : ∀R,0≤F R) :
    (selectedSum H X L select (fun R => ENNReal.ofReal (F R))).toReal=selectedSum H X L select F := by
  unfold selectedSum
  rw [ENNReal.toReal_sum (fun p _ => by split_ifs <;> simp)]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact ENNReal.toReal_ofReal (hF _)
  · rfl

lemma selectedSum_pos_neg (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (select : Pair H X L→Prop) (F : (Fin 2→ℝ)→ℝ) :
    selectedSum H X L select F=selectedSum H X L select (fun R => max (F R) 0)-
      selectedSum H X L select (fun R => max (-F R) 0) := by
  unfold selectedSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact (WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm
  · simp only [sub_zero]

variable (MI : MirzakhaniIntegration G H T)
include MI in
lemma disjoint_real_measurable (L : ℝ) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => selectedSum H X L (Disjoint H T) F) := by
  have hm (q : (Fin 2→ℝ)→ℝ) (hq : Measurable q) (hqp : ∀R,0≤q R) :
      Measurable (fun X : G.Moduli g n (fun _ => 0) => selectedSum H X L (Disjoint H T) q) := by
    have hh := (disjointSum_measurable H T MI (g:=g) (n:=n) L
      (fun R => ENNReal.ofReal (q R)) (ENNReal.measurable_ofReal.comp hq)).ennreal_toReal
    have he : (fun X : G.Moduli g n (fun _ => 0) =>
        (selectedSum H X L (Disjoint H T) (fun R => ENNReal.ofReal (q R))).toReal)=
        fun X => selectedSum H X L (Disjoint H T) q := by
      funext X
      exact selectedSum_ofReal_toReal H X L _ q hqp
    rw [he] at hh
    exact hh
  have hp := hm (fun R => max (F R) 0) (hF.max measurable_const) (fun _ => le_max_right _ _)
  have hn := hm (fun R => max (-F R) 0) (hF.neg.max measurable_const) (fun _ => le_max_right _ _)
  have he : (fun X : G.Moduli g n (fun _ => 0) => selectedSum H X L (Disjoint H T) F)=
      fun X => selectedSum H X L (Disjoint H T) (fun R => max (F R) 0)-
        selectedSum H X L (Disjoint H T) (fun R => max (-F R) 0) := by
    funext X
    exact selectedSum_pos_neg H X L _ F
  rw [he]
  exact hp.sub hn

/-- Original finite pair splitting gives the actual nondisjoint statistic
as the difference of the full product, diagonal and disjoint catalogues. -/
lemma weightedSum_product_diff (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f1 f2 : ℝ→ℝ) :
    weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))=
      simpleSum H X L f1*simpleSum H X L f2-
        simpleSum H X L (fun t => f1 t*f2 t)-
          selectedSum H X L (Disjoint H T) (fun R => f1 (R 0)*f2 (R 1)) := by
  have hp := pairSum_eq_three H T X L (fun R => f1 (R 0)*f2 (R 1))
  rw [pairSum_product] at hp
  have hd := diagonalWeightSum_eq_single H X L f1 f2
  unfold diagonalWeightSum at hd
  unfold weightedSum
  linarith

include MI in
/-- Measurability is DERIVED from true one-edge integrability and generic
actual disjoint MI, not a new intersecting-pair Borel field. -/
theorem weightedSum_eventual_measurability :
    ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀L : ℝ,0≤L →
      ∀f1 f2 : ℝ→ℝ,Measurable f1 → Measurable f2 → ∀C1 C2 : ℝ,
      (∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) → (∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) →
        AEStronglyMeasurable (fun X : G.Moduli g n (fun _ => 0) =>
          weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))) (wpProbability G g n) := by
  obtain ⟨N,hN⟩ := simpleSum_integrable_and_mean H T MI
  refine ⟨N,?_⟩
  intro g hg n L hL f1 f2 hf1 hf2 C1 C2 h1 h2
  have hi1 := (hN g hg n L hL f1 hf1 C1 h1).1.aestronglyMeasurable
  have hi2 := (hN g hg n L hL f2 hf2 C2 h2).1.aestronglyMeasurable
  have hip := (hN g hg n L hL (fun t => f1 t*f2 t) (hf1.mul hf2) (C1*C2)
    (product_test_bound L hL f1 f2 C1 C2 h1 h2)).1.aestronglyMeasurable
  have hd : AEStronglyMeasurable (fun X : G.Moduli g n (fun _ => 0) =>
      selectedSum H X L (Disjoint H T) (fun R => f1 (R 0)*f2 (R 1))) (wpProbability G g n) :=
    (disjoint_real_measurable H T MI (g:=g) (n:=n) L
    (fun R => f1 (R 0)*f2 (R 1))
    (((hf1.comp (measurable_pi_apply 0))).mul (hf2.comp (measurable_pi_apply 1)))).aestronglyMeasurable
  have he : (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1)))=
      fun X => simpleSum H X L f1*simpleSum H X L f2-
        simpleSum H X L (fun t => f1 t*f2 t)-
          selectedSum H X L (Disjoint H T) (fun R => f1 (R 0)*f2 (R 1)) := by
    funext X
    exact weightedSum_product_diff H T X L f1 f2
  rw [he]
  exact ((hi1.mul hi2).sub hip).sub hd

end WP.V5.Stage1.IntersectingPairs
