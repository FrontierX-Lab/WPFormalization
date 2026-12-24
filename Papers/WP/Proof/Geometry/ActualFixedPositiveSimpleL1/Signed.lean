import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.Nonnegative

/-! Genuine positive and negative parts of the physical scalar weight.
No smoothness of those parts, sign assumption on the original test, or
commutation of taking positive parts with a repetition sum is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean WP.V5.DenseSimple
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
theorem original_positive_fixed_signed_simple_l1 (g : ℕ) (hg : 1≤g) (L : ℝ) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => |f t| * t) (Icc (0 : ℝ) L)) :
    (∀ᶠ n in atTop, Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      simpleSum H X L f/(n : ℝ)) (wpProbability G g n)) ∧
    Tendsto (fun n => ∫ X : G.Moduli g n (fun _ => 0),
      |simpleSum H X L f/(n : ℝ)-∫ t in Icc (0 : ℝ) L,
        f t*t*criticalPlanarDensity P G t| ∂wpProbability G g n) atTop (𝓝 0) := by
  let fp (t : ℝ) := max (f t) 0
  let fn (t : ℝ) := max (-f t) 0
  have hJ := jacobian_positive_parts L f hf hJac
  have hP := original_positive_fixed_nonnegative_simple_l1 H T MI A AC B g hg L hL fp
    (hf.max measurable_const) (fun _ => le_max_right _ _) hJ.1
  have hN := original_positive_fixed_nonnegative_simple_l1 H T MI A AC B g hg L hL fn
    (hf.neg.max measurable_const) (fun _ => le_max_right _ _) hJ.2
  have hsplit (n : ℕ) (X : G.Moduli g n (fun _ => 0)) :
      simpleSum H X L f=simpleSum H X L fp-simpleSum H X L fn := by
    unfold simpleSum
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => positive_parts_identity _)
  have hCrit : (∫ t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t) =
      (∫ t in Icc (0 : ℝ) L, fp t*t*criticalPlanarDensity P G t)-
        (∫ t in Icc (0 : ℝ) L, fn t*t*criticalPlanarDensity P G t) := by
    rw [←integral_sub (critical_jacobian_test_integrable P G L fp hJ.1)
      (critical_jacobian_test_integrable P G L fn hJ.2)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      dsimp only
      rw [←sub_mul,←sub_mul,←positive_parts_identity (f t)])
  have hInt : ∀ᶠ n in atTop, Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      simpleSum H X L f/(n : ℝ)) (wpProbability G g n) := by
    filter_upwards [hP.1,hN.1] with n hp hn
    apply (hp.sub hn).congr
    exact Eventually.of_forall (fun X => by
      change simpleSum H X L fp/(n : ℝ)-simpleSum H X L fn/(n : ℝ)=
        simpleSum H X L f/(n : ℝ)
      rw [hsplit,sub_div])
  refine ⟨hInt,?_⟩
  have ht := hP.2.add hN.2
  simp only [add_zero] at ht
  apply squeeze_zero' (Eventually.of_forall (fun n => integral_nonneg (fun X => abs_nonneg _))) ?_ ht
  filter_upwards [hInt,hP.1,hN.1,eventually_ge_atTop (3 : ℕ)] with n hi hp hn hge
  let : IsProbabilityMeasure (wpProbability G g n) := actual_wp_probability_large_cusp (G:=G) g n hge
  have hpa := (hp.sub (integrable_const (∫ t in Icc (0 : ℝ) L,
    fp t*t*criticalPlanarDensity P G t))).abs
  have hna := (hn.sub (integrable_const (∫ t in Icc (0 : ℝ) L,
    fn t*t*criticalPlanarDensity P G t))).abs
  dsimp only [Pi.sub_apply] at hpa hna
  have heAdd := integral_add hpa hna
  rw [←heAdd]
  apply integral_mono (hi.sub (integrable_const _)).abs (hpa.add hna)
  intro X
  have he : simpleSum H X L f/(n : ℝ)-(∫ t in Icc (0 : ℝ) L,
        f t*t*criticalPlanarDensity P G t) =
      (simpleSum H X L fp/(n : ℝ)-(∫ t in Icc (0 : ℝ) L, fp t*t*criticalPlanarDensity P G t))-
        (simpleSum H X L fn/(n : ℝ)-(∫ t in Icc (0 : ℝ) L, fn t*t*criticalPlanarDensity P G t)) := by
    rw [hsplit,hCrit]
    ring
  dsimp only [Pi.add_apply,Pi.sub_apply]
  rw [he]
  exact abs_sub _ _

end WP.V5.PositiveFixedSimple
