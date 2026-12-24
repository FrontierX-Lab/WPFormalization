import Papers.WP.Proof.Geometry.Sampling.Moments
import Papers.WP.Proof.Probability.Laplace.CompactMoments

/-! Distributions of finitely many anchored conditional averages. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

open WP.Probability

def SampleWeak (Xn : ℕ → PolishPointedProbability) (X : PolishPointedProbability) : Prop :=
  ∀ k (f : BoundedContinuousFunction (SampledMatrix k) ℝ),
    Tendsto (fun n => ∫ m, f m ∂finiteSampleLaw (Xn n) k)
      atTop (𝓝 (∫ m, f m ∂finiteSampleLaw X k))

variable {k : ℕ} {I : Type}

theorem feature_continuous (F : Test k) (X : PolishPointedProbability) :
    Continuous (feature F X) := by
  have h := F.continuous.comp (datum_continuous X k)
  exact continuous_of_dominated
    (F := fun p x => F (datum X p x))
    (fun _ => (h.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => F.norm_coe_le_norm _) (integrable_const ‖F‖)
    (ae_of_all _ fun _ => h.comp (continuous_id.prodMk continuous_const))

structure Tests (k : ℕ) (I : Type) where
  val : I → Test k
  bound : ∀ i x, val i x ∈ Set.Icc (0 : ℝ) 1

namespace Tests

variable (F : Tests k I)

def profile (X : PolishPointedProbability) (p : Fin k → X) : CompactCube I :=
  fun i => ⟨feature (F.val i) X p, by
    have hm : Continuous (fun x => F.val i (datum X p x)) :=
      (F.val i).continuous.comp ((datum_continuous X k).comp
        (continuous_const.prodMk continuous_id))
    have hi : Integrable (fun x => F.val i (datum X p x)) X.measure :=
      Integrable.mono' (integrable_const ‖F.val i‖) hm.aestronglyMeasurable
        (ae_of_all _ fun _ => (F.val i).norm_coe_le_norm _)
    exact ⟨integral_nonneg (fun x => (F.bound i _).1),
      (integral_mono hi (integrable_const (1 : ℝ)) (fun _ => (F.bound i _).2)).trans
        (by simp)⟩⟩

theorem continuous_profile (X : PolishPointedProbability) : Continuous (F.profile X) :=
  continuous_pi fun i => (feature_continuous (F.val i) X).subtype_mk _

variable [Countable I]

def law (X : PolishPointedProbability) : ProbabilityMeasure (CompactCube I) :=
  ⟨(sample X.measure k).map (F.profile X), by infer_instance⟩

theorem law_moment (X : PolishPointedProbability) (s : Finset I) (a : I → ℕ) :
    (∫ u, ∏ i ∈ s, (u i : ℝ) ^ a i ∂(F.law X : Measure (CompactCube I))) =
      ∫ p, ∏ j : (Σ i : s, Fin (a i)), feature (F.val j.1) X p ∂sample X.measure k := by
  unfold law
  change (∫ u, ∏ i ∈ s, (u i : ℝ) ^ a i
    ∂((sample X.measure k).map (F.profile X))) = _
  rw [integral_map (F.continuous_profile X).measurable.aemeasurable
    (show Continuous (fun u : CompactCube I => ∏ i ∈ s, (u i : ℝ) ^ a i) by
      fun_prop).aestronglyMeasurable]
  congr 1
  funext p
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (Finset.prod_coe_sort s (fun i => feature (F.val i) X p ^ a i)).symm

theorem law_tendsto {Xn : ℕ → PolishPointedProbability} {X : PolishPointedProbability}
    (h : SampleWeak Xn X) : Tendsto (fun n => F.law (Xn n)) atTop (𝓝 (F.law X)) := by
  apply probabilityMeasure_tendsto_cube_of_monomial_moments
  intro s a
  have hh := h _ (momentTest (fun j : (Σ i : s, Fin (a i)) => F.val j.1))
  simp only [integral_momentTest] at hh
  simp only [law_moment]
  exact hh

end Tests

end WP.V5.MeasuredGeometry.Sampling
