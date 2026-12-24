import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueBasis

/-! Coordinatewise (K.19) control transfers the original disjoint model
bin laws to the genuine spectral deficit process of (16.4). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open Set MeasureTheory Filter WP.Probability WP.External WP.External.HyperbolicPacking
open scoped ENNReal NNReal Topology

namespace WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Spectral.HeckeScalarProof
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.PantsEnergy

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
  (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
  (n : ℕ → ℕ)

/-- Exact vague law of the original moved spectral point measure follows
from its proved native K.19 count transfer and the original disjoint model
bin laws. Only those two original ingredients remain visible. -/
theorem wp_actual_moving_edge_vague_from_model_and_prefixes
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hIntegral : ∀ a : ℝ, 0<a → ∀ᶠ g in atTop, Integrable (fun X =>
      |(sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X).toReal -
        (pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2):ℝ)|) (wpProbability G g (n g)))
    (hError : ∀ a : ℝ, 0<a → Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _=>0),
      |(sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X).toReal -
        (pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2):ℝ)| ∂wpProbability G g (n g)) atTop (𝓝 0))
    (hModel : ∀ (d : ℕ) (a b : Fin d→ℝ) (ha : ∀ i,0<a i) (hab : ∀ i,a i<b i),
      DisjointWindows EdgeDeficit (fun i => movingDeficitWindow (a i) (b i) (ha i)) →
      LawConverges (fun g => wpProbability G g (n g))
        (fun g X i => pantsEnergyCount H X (1/4-a i*(cuspScale g (n g))^2) -
          pantsEnergyCount H X (1/4-b i*(cuspScale g (n g))^2))
        (productPoissonMeasure (fun i => Real.toNNReal (edgeIntensityConstant/a i-edgeIntensityConstant/b i))) id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id := by
  apply wp_actual_moving_edge_vague_of_interval_laws hG Q n
  intro d a b ha hab
  dsimp only
  intro hdis
  let μ g := wpProbability G g (n g)
  let Ω g := G.Moduli g (n g) (fun _=>0)
  let bins (i : Fin d) := movingDeficitWindow (a i) (b i) (ha i)
  let X (g : ℕ) (x : Ω g) := windowCountVector EdgeDeficit bins (movingSourceDeficitPoint hG Q g (n g) x)
  let t (g : ℕ) (a : ℝ) := 1/4-a*(cuspScale g (n g))^2
  let Z (g : ℕ) (x : Ω g) (i : Fin d) := pantsEnergyCount H x (t g (a i))-pantsEnergyCount H x (t g (b i))
  let E (a : Fin d→ℝ) (g : ℕ) := {x : Ω g |
    (fun i => movingSourcePrefixCount hG Q g (n g) (a i) x) ≠
      (fun i => pantsEnergyCount H x (t g (a i)))}
  let F (g : ℕ) := toMeasurable (μ g) (E a g ∪ E b g)
  have hb (i : Fin d) : 0<b i := (ha i).trans (hab i)
  have hE (r : Fin d→ℝ) (hr : ∀ i,0<r i) :
      Tendsto (fun g => (μ g).real (E r g)) atTop (𝓝 0) :=
    wp_moving_joint_prefix_mismatch_tendsto_zero hG Q n hPos d r hr
      (fun i => hIntegral (r i) (hr i)) (fun i => hError (r i) (hr i))
  have hF : Tendsto (fun g => (μ g).real (F g)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => measureReal_nonneg) ?_ (by simpa only [add_zero] using (hE a ha).add (hE b hb))
    intro g
    let _ : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    change (μ g).real (toMeasurable (μ g) (E a g ∪ E b g)) ≤ (μ g).real (E a g)+(μ g).real (E b g)
    rw [measureReal_def,measure_toMeasurable]
    exact measureReal_union_le _ _
  have hμ : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hX : ∀ᶠ g in atTop, AEMeasurable (X g) (μ g) := by
    apply Eventually.of_forall
    intro g
    have hm := Measurable.of_eval (fun i => pointMeasure_vague_count_measurable (bins i))
    exact (hm.comp (movingSourceDeficitPoint_measurable hG Q g (n g))).aemeasurable
  have hZ : ∀ᶠ g in atTop, AEMeasurable (Z g) (μ g) := by
    filter_upwards [hPos] with g hg
    have ht (a : ℝ) (ha : 0<a) : t g a<1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hg))
    exact (Measurable.of_eval (fun i =>
      (pantsEnergyCount_measurable_below_quarter H (t g (a i)) (ht _ (ha i))).sub
        (pantsEnergyCount_measurable_below_quarter H (t g (b i)) (ht _ (hb i))))).aemeasurable
  have hEq : ∀ᶠ g in atTop, ∀ x : Ω g, x∉F g → X g x=Z g x := by
    filter_upwards [hPos,eventually_ge_atTop (2:ℕ)] with g hc hg x hx
    have hAn : x∉E a g := fun h => hx (subset_toMeasurable (μ g) _ (Or.inl h))
    have hBn : x∉E b g := fun h => hx (subset_toMeasurable (μ g) _ (Or.inr h))
    have hA := not_not.mp hAn
    have hB := not_not.mp hBn
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    funext i
    change (movingSourceDeficitPoint hG Q g (n g) x).count EdgeDeficit (bins i)=Z g x i
    rw [movingSourceDeficitPoint_interval_count hG Q g (n g) hs hc (a i) (b i) (ha i) (hab i).le x]
    exact congrArg₂ Nat.sub (congrFun hA i) (congrFun hB i)
  have hRate : windowRates EdgeDeficit movingEdgeIntensity bins =
      fun i => Real.toNNReal (edgeIntensityConstant/a i-edgeIntensityConstant/b i) := by
    funext i
    simp only [windowRates,bins,movingDeficitWindow_intensity (a i) (b i) (ha i) (hab i).le,ENNReal.ofReal,ENNReal.toNNReal_coe]
  change LawConverges μ X (productPoissonMeasure (windowRates EdgeDeficit movingEdgeIntensity bins)) id
  rw [hRate]
  exact lawConverges_of_eq_off_bad_events μ X Z _ id hμ hX hZ F
    (Eventually.of_forall (fun _ => measurableSet_toMeasurable _ _)) hEq hF (hModel d a b ha hab hdis)

end WP.V5.Stage1.LiteralCutTransplant
