import Papers.WP.Proof.Local.ActualAnnularSimpleMean.OldCatalogue
import Papers.WP.Proof.Local.AnnularSecondMoment.Catalogue
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic
import Papers.WP.Proof.RandomGeometry.PantsWindowIntegrability
import Papers.WP.Proof.Geometry.ActualPrimitiveCount
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! Finite W.8 integrability on the original source, including the exceptional
orbifold signatures. Only measurability of the ordinary orbit sums is used. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory
open scoped Classical ENNReal UpperHalfPlane
namespace WP.V5.AnnularMean
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.ParabolicMean WP.V5.Local.AnnularVariance WP.V5.RawFibre
open WP.Critical WP.Critical.PrimitivePacking
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositiveTupleSplit
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (MI : MirzakhaniIntegration G H T)

include AC in
private theorem actualSimpleFamily_card_bound {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (R : ℝ) :
    (actualSimpleFamily (A.model g n X) R).card ≤ primitiveCountBound (physicalArea g n) R := by
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
  let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
  have hDom := AC.complete_domain g n X
  have hFinite := source_lift_finite_area B.surface hDom l
  let e := primitiveEquiv B.surface hDom B.curves l
  have hSub : (actualSimpleFamily B R).map e.toEmbedding ⊆
      ActualSurface.shortClassesOfFiniteArea l.group hFinite R := by
    intro c hc
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hc
    apply (ActualSurface.mem_shortClassesOfFiniteArea l.group hFinite R _).mpr
    change Classes.length l.group (e γ) ≤ R
    rw [primitiveEquiv_length B.surface hDom B.curves l γ]
    exact (B.curves.mem_short R γ).mp (Finset.mem_filter.mp hγ).1
  have hArea : OrbitSurface.area l.group univ = ENNReal.ofReal (physicalArea g n) := by
    calc
      _ = B.surface.area univ := by
        simpa only [Set.preimage_univ] using
          (sourceIsometry_area B.surface hDom l).measure_preimage
            (s := univ) MeasurableSet.univ
      _ = _ := by
        rw [B.gauss_bonnet]
        have he := B.euler_eq
        change B.negativeEuler + 2 = 2 * B.genus + B.cusps + B.boundaries at he
        rw [show B.genus = g from (A.topology g n X).1,
          show B.cusps = n from (A.topology g n X).2,
          show B.boundaries = 0 from A.cusped g n X, Nat.add_zero] at he
        have hr : (B.negativeEuler : ℝ) + 2 = 2*(g : ℝ) + (n : ℝ) := by exact_mod_cast he
        congr 2
        linarith
  rw [←Finset.card_map e.toEmbedding]
  exact (Finset.card_le_card hSub).trans (ActualSurface.actual_short_card_bound
    l.group hFinite _ R (by rw [hArea, ENNReal.toReal_ofReal (physicalArea_pos g n hs).le]))

include MI AC in
private theorem measurable_actual_signed_waist {g n : ℕ} (R : ℝ) (q : ℝ → ℝ)
    (hq : Measurable q) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualSimpleSum (A.model g n X) R q) := by
  have hPositive (f : ℝ → ℝ) (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) :
      Measurable (fun X : G.Moduli g n (fun _ => 0) => actualSimpleSum (A.model g n X) R f) := by
    let weight (x : Fin 1 → ℝ) := cutLengthTest 1 R x * ENNReal.ofReal (f (x 0))
    have hW : Measurable weight := (cutLengthTest_measurable 1 R).mul
      ((hf.comp (measurable_pi_apply 0)).ennreal_ofReal)
    have hS : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
        (∑ o : T.Orbit g n 1, T.orbitSum o weight X).toReal) :=
      (Finset.measurable_sum _ fun o _ => MI.orbitSum_measurable o _ hW).ennreal_toReal
    convert hS using 1
    funext X
    dsimp only [weight]
    rw [old_simple_catalogue T X R (fun x => ENNReal.ofReal (f x)), ← actual_simple_sum_eq A T AC]
    unfold actualSimpleSum
    rw [← ENNReal.ofReal_sum_of_nonneg (fun γ _ => h₀ _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun γ _ => h₀ _))]
  let u (x : ℝ) := max (q x) 0
  let v (x : ℝ) := max (-q x) 0
  have hm := (hPositive u (hq.max measurable_const) (fun _ => le_max_right _ _)).sub
    (hPositive v (hq.neg.max measurable_const) (fun _ => le_max_right _ _))
  convert hm using 1
  funext X
  unfold actualSimpleSum
  rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  exact (WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm

include MI AC in
/-- The original signed annular statistic of (W.8) is measurable and
integrable for every stable type, including (1,1) and (2,0). -/
theorem original_waist_integrable_all_signatures {g n : ℕ} (hs : WP.Stable g n)
    (R : ℝ) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    let waist (X : G.Moduli g n (fun _ => 0)) :=
      ∑' γ : SimpleCurve (A.model g n X),
        hyperbolicSignedFibre ((A.model g n X).curves.length γ.val)
          ((A.model g n X).curves.representative γ.val).period_pos R j (extendWindowTest f.val)
    Measurable waist ∧ Integrable waist (wpProbability G g n) := by
  dsimp only
  simp_rw [source_annular_sum_eq _ R j hj f.val]
  obtain ⟨K, _, hB⟩ := f.property.2
  obtain ⟨M, hM, hQ, hBound⟩ := actual_annular_weight_bounded
      R j hj f.val f.property.1 K hB
  let mu := wpProbability G g n
  let : IsFiniteMeasure mu := WP.RandomGeometry.wpProbability_isFinite G g n
  let N := primitiveCountBound (physicalArea g n) R
  have hm := measurable_actual_signed_waist A T AC MI (g := g) (n := n) R _ hQ
  refine ⟨hm, Integrable.of_bound hm.aestronglyMeasurable ((N : ℝ) * M) ?_⟩
  exact ae_of_all _ fun X => by
    rw [Real.norm_eq_abs, actualSimpleSum]
    calc
      _ ≤ ∑ γ ∈ actualSimpleFamily (A.model g n X) R, |annularWeight R j f.val
          ((A.model g n X).curves.length γ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ actualSimpleFamily (A.model g n X) R, M :=
        Finset.sum_le_sum (fun _ _ => hBound _)
      _ ≤ (N : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hM
        exact_mod_cast actualSimpleFamily_card_bound A T AC hs X R

end WP.V5.AnnularMean
