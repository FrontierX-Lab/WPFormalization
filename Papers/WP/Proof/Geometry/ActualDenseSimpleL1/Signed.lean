import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Nonnegative

/-! Signed Borel physical weights are handled by their genuine positive
and negative parts. Smoothness is never assumed for these parts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist

lemma positive_parts_identity (x : ℝ) : x = max x 0-max (-x) 0 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_right (by linarith),sub_zero]
  · rw [max_eq_right h,max_eq_left (by linarith),zero_sub,neg_neg]

lemma jacobian_positive_parts (L : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => |f t| * t) (Icc (0 : ℝ) L)) :
    IntegrableOn (fun t => max (f t) 0 * t) (Icc (0 : ℝ) L) ∧
      IntegrableOn (fun t => max (-f t) 0 * t) (Icc (0 : ℝ) L) := by
  constructor
  · apply Integrable.mono' hJac ((hf.max measurable_const).mul measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change |max (f t) 0*t| ≤ _
    rw [abs_of_nonneg (mul_nonneg (le_max_right _ _) ht.1)]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) ht.1
  · apply Integrable.mono' hJac
      ((hf.neg.max measurable_const).mul measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change |max (-f t) 0*t| ≤ _
    rw [abs_of_nonneg (mul_nonneg (le_max_right _ _) ht.1)]
    exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) ht.1

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
theorem original_signed_simple_dense_l1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => |f t| * t) (Icc (0 : ℝ) L)) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      simpleSum H X L f / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |simpleSum H X L f / (ns i : ℝ) -
        ∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  let fp (t : ℝ) := max (f t) 0
  let fn (t : ℝ) := max (-f t) 0
  have hJ := jacobian_positive_parts L f hf hJac
  have hP := original_nonnegative_simple_dense_l1 H T MI A AC B gs ns hg hd L hL fp
    (hf.max measurable_const) (fun _ => le_max_right _ _) hJ.1
  have hN := original_nonnegative_simple_dense_l1 H T MI A AC B gs ns hg hd L hL fn
    (hf.neg.max measurable_const) (fun _ => le_max_right _ _) hJ.2
  have hsplit {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
      simpleSum H X L f = simpleSum H X L fp-simpleSum H X L fn := by
    unfold simpleSum
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun γ _ => positive_parts_identity _)
  have hCrit : (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t) =
      (∫t in Icc (0 : ℝ) L, fp t*t*criticalPlanarDensity P G t)-
        (∫t in Icc (0 : ℝ) L, fn t*t*criticalPlanarDensity P G t) := by
    rw [←integral_sub (critical_jacobian_test_integrable P G L fp hJ.1)
      (critical_jacobian_test_integrable P G L fn hJ.2)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      change f t*t*criticalPlanarDensity P G t =
        fp t*t*criticalPlanarDensity P G t-fn t*t*criticalPlanarDensity P G t
      calc
        _ = (fp t-fn t)*t*criticalPlanarDensity P G t :=
          congrArg (fun a => a*t*criticalPlanarDensity P G t) (positive_parts_identity (f t))
        _ = _ := by ring)
  have hInt : ∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      simpleSum H X L f / (ns i : ℝ)) (wpProbability G (gs i) (ns i)) := by
    filter_upwards [hP.1,hN.1] with i hpi hni
    exact (hpi.sub hni).congr (Eventually.of_forall (fun X => by
      change simpleSum H X L fp / (ns i : ℝ)-simpleSum H X L fn / (ns i : ℝ) =
        simpleSum H X L f / (ns i : ℝ)
      rw [hsplit,sub_div]))
  refine ⟨hInt,?_⟩
  have ht := hP.2.add hN.2
  simp only [add_zero] at ht
  apply squeeze_zero' (Eventually.of_forall (fun i =>
    integral_nonneg (fun X => abs_nonneg _))) ?_ ht
  filter_upwards [hInt,hP.1,hN.1,
    actual_wp_probability_eventually (G:=G) gs ns hg (cusps_tendsto gs ns hg hd)]
    with i hi hpi hni hp
  let : IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := hp
  have hpa : Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      |simpleSum H X L fp / (ns i : ℝ)-
        (∫t in Icc (0 : ℝ) L, fp t*t*criticalPlanarDensity P G t)|)
        (wpProbability G (gs i) (ns i)) := (hpi.sub (integrable_const _)).abs
  have hna : Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      |simpleSum H X L fn / (ns i : ℝ)-
        (∫t in Icc (0 : ℝ) L, fn t*t*criticalPlanarDensity P G t)|)
        (wpProbability G (gs i) (ns i)) := (hni.sub (integrable_const _)).abs
  have heAdd := integral_add hpa hna
  rw [←heAdd]
  apply integral_mono (hi.sub (integrable_const _)).abs (hpa.add hna)
  intro X
  have he : simpleSum H X L f / (ns i : ℝ)-
      (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t) =
      (simpleSum H X L fp / (ns i : ℝ)-
        (∫t in Icc (0 : ℝ) L, fp t*t*criticalPlanarDensity P G t)) -
      (simpleSum H X L fn / (ns i : ℝ)-
        (∫t in Icc (0 : ℝ) L, fn t*t*criticalPlanarDensity P G t)) := by
    rw [hsplit,hCrit]
    ring
  change |simpleSum H X L f / (ns i : ℝ)-
      (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)| ≤
    |simpleSum H X L fp / (ns i : ℝ)-
      (∫t in Icc (0 : ℝ) L, fp t*t*criticalPlanarDensity P G t)| +
    |simpleSum H X L fn / (ns i : ℝ)-
      (∫t in Icc (0 : ℝ) L, fn t*t*criticalPlanarDensity P G t)|
  rw [he]
  exact abs_sub _ _

end WP.V5.DenseSimple
