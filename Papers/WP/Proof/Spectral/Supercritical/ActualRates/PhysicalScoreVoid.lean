import Papers.WP.Proof.Spectral.Supercritical.ActualRates.BoundedDensityScoreLaw
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.GapSurvival

/-! The first physical score, before matching the process to eigenvalues. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Stage1.SupercriticalPlanarScore
open WP WP.External WP.Probability WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Stage1.PruningScoreLawTransfer WP.V5.Stage1.SupercriticalActualRates
open WP.V5.Task2.CriticalMoving.Next
open Filter MeasureTheory Set
open scoped ENNReal NNReal _root_.Topology

/-- The constructive score intensity is exactly the original (2t,dt)
intensity used for the Section 17 spectral target. -/
theorem quadraticLengthIntensity_eq_supercriticalIntensity :
    quadraticLengthIntensity = supercriticalIntensity := by
  apply Measure.ext_of_Icc
  intro a b hab
  have hset : Icc a b \ {a} = Ioc a b := by
    ext x
    simp [lt_iff_le_and_ne,and_assoc,and_left_comm]
  have hdiff : Iic b \ Iic a = Ioc a b := Iic_sdiff_Iic
  calc
    quadraticLengthIntensity (Icc a b) = quadraticLengthIntensity (Ioc a b) := by
      rw [←hset,measure_sdiff_null (quadraticLengthIntensity_singleton a)]
    _ = supercriticalIntensity (Ioc a b) := by
      rw [←hdiff,measure_sdiff (Iic_subset_Iic.mpr hab) nullMeasurableSet_Iic
          (by rw [quadraticLengthIntensity_Iic]; exact ENNReal.ofReal_ne_top),
        measure_sdiff (Iic_subset_Iic.mpr hab) nullMeasurableSet_Iic
          (by rw [supercriticalIntensity_Iic]; exact ENNReal.ofReal_ne_top),
        quadraticLengthIntensity_Iic,quadraticLengthIntensity_Iic,
        supercriticalIntensity_Iic,supercriticalIntensity_Iic]
    _ = supercriticalIntensity (Icc a b) := by
      rw [←hset,measure_sdiff_null (supercriticalIntensity_singleton a)]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include T C MI in
/-- The chance that all original physical waist scores exceed a fixed
threshold tends to the exact (e^{-t^2}) void probability. -/
theorem original_supercritical_physical_score_void (gs ns : ℕ → ℕ)
    (hgs : Tendsto gs atTop atTop)
    (hfast : Tendsto (fun i => (ns i:ℝ)/Real.sqrt (gs i)) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ i in atTop, (ns i:ℝ) ≤ M*(gs i:ℝ)) (t : ℝ≥0) :
    Tendsto (fun i => wpProbability G (gs i) (ns i)
      {X | ∀ k ∈ Finset.range (ns i-1), H.planarCount X (k+2)
        ((t : ℝ)*((k : ℝ)+1)/(supercriticalScale P (gs i) (ns i)/physicalP)) = 0})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-((t:ℝ)^2))))) := by
  obtain ⟨Q,hQ,hlaw⟩ := original_supercritical_score_poisson H T C MI gs ns hgs hfast M hM hDensity
  let μ i := wpProbability G (gs i) (ns i)
  let Y (i : ℕ) (X : G.Moduli (gs i) (ns i) (fun _ => 0)) := originalSupercriticalScorePoint H X
  let B : Fin 1 → RelCompactBorelWindow ℝ≥0 := fun _ => nnrealPrefixWindow t
  let Z (i : ℕ) X := windowCountVector ℝ≥0 B (Y i X)
  let r := windowRates ℝ≥0 quadraticLengthIntensity B
  have he : ∀ᶠ i in atTop, 2 ≤ gs i ∧ 2 ≤ ns i := by
    filter_upwards [hgs.eventually_ge_atTop (2:ℕ),hfast.eventually_ge_atTop (2:ℝ)] with i hi hj
    refine ⟨hi,?_⟩
    have h1 : (1:ℝ) ≤ gs i := by exact_mod_cast (show 1 ≤ gs i by omega)
    have hS : 1 ≤ Real.sqrt (gs i:ℝ) := by simpa using Real.sqrt_le_sqrt h1
    have hh := (le_div_iff₀ (zero_lt_one.trans_le hS)).mp hj
    exact_mod_cast (show (2:ℝ) ≤ ns i by linarith)
  have hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i) := he.mono (fun i hi => by
    apply wpProbability_isProbabilityMeasure G _ _ (by unfold Stable; omega)
    intro h
    have hv := WP.Spectral.spectral_cusp_volume_pos P G (gs i) (ns i) hi.1 (by omega)
    simp [cuspVolume,wpVolume,h] at hv)
  have hm : ∀ᶠ i in atTop, AEMeasurable (Y i) (μ i) :=
    Eventually.of_forall (fun i => finiteTypeScorePoint_aemeasurable H _ (ns i-1) (μ i))
  have hLimit := prefix_vector_law_of_point_law μ Y hprob hm Q
    (fun s => poisson_pointMeasure_no_atom_at quadraticLengthIntensity Q hQ s
      (quadraticLengthIntensity_singleton s)) hlaw (fun _ : Fin 1 => t)
  have hMap := hQ 1 B (fun i j hne => (hne (Subsingleton.elim i j)).elim)
  have hZ : LawConverges μ Z (productPoissonMeasure r) id := by
    intro f
    have hf := hLimit f
    change Tendsto (fun i => ∫ x, f (Z i x) ∂μ i) atTop
      (𝓝 (∫ x, f (windowCountVector ℝ≥0 B x) ∂(Q : Measure _))) at hf
    have hmf := integral_map hMap.aemeasurable f.continuous.aestronglyMeasurable
    rw [hMap.map_eq] at hmf
    rwa [←hmf] at hf
  have hZm : ∀ᶠ i in atTop, Measurable (Z i) := he.mono (fun i hi => by
    apply Measurable.of_eval
    intro j
    change Measurable (fun X => (Y i X).count ℝ≥0 (nnrealPrefixWindow t))
    simp_rw [Y,originalSupercriticalScorePoint_prefix H (show 1 ≤ gs i by omega) hi.2]
    exact Finset.measurable_sum _ (fun _ _ => H.measurable_planarCount _ _ _ _))
  have h := poisson_void_probability_tendsto μ Z r hZm hZ 0
  have hr : (r 0 : ℝ) = (t:ℝ)^2 := by
    change (quadraticLengthIntensity (Iic t)).toReal = _
    rw [quadraticLengthIntensity_Iic,ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [hr] at h
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards [he] with i hi
  let _ : IsFiniteMeasure (μ i) := wpProbability_isFinite G (gs i) (ns i)
  change ENNReal.ofReal ((μ i).real {X | Z i X 0=0}) = _
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  ext X
  change (originalSupercriticalScorePoint H X).count ℝ≥0 (nnrealPrefixWindow t) = 0 ↔ _
  rw [originalSupercriticalScorePoint_prefix H (show 1 ≤ gs i by omega) hi.2]
  constructor
  · intro hz k hk
    apply Nat.eq_zero_of_le_zero
    rw [←hz]
    exact Finset.single_le_sum (f := fun j => H.planarCount X (j+2)
      ((t:ℝ)*((j:ℝ)+1)/(supercriticalScale P (gs i) (ns i)/physicalP)))
      (fun _ _ => Nat.zero_le _) hk
  · exact Finset.sum_eq_zero

end WP.V5.Stage1.SupercriticalPlanarScore
