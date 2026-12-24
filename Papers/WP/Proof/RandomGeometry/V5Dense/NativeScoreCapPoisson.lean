import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapTuples
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarLimit
import Papers.WP.Proof.Probability.FactorialMomentsPositive
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The P.1 Poisson count in a fixed positive compact mark band, on the
actual native score catalogue used by the P.2/P.3 variational cutoffs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
open Set Filter MeasureTheory
open scoped NNReal ENNReal UpperHalfPlane MatrixGroups Classical BigOperators Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicThin
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.EndpointWaists
open WP.V5.DenseShifts WP.V5.DenseScales WP.V5.DenseGeometry WP.V5.DenseAllrCutCode
open ProbabilityTheory

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T) (Col : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _ => 0), Fin (n g) ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g (n g) X).group)
local notation "M" g:max => G.Moduli g (n g) (fun _ => 0)
local notation "μ" g:max => wpProbability G g (n g)

variable (R : ℝ≥0) (a b : ℝ)
local notation "Z" g:max X:max =>
  Fintype.card (NativeScoreCapCandidatesAtLift A hc T X (R : ℝ) (Ioc a b)
    (chosenAmbientWPLift W₀ g (n g) X) (β g X))
local notation "λ₀" => ((R:ℝ)^2*(capMarkGammaLaw : Measure ℝ).real (Ioc a b))

include Slices MI Col in
private theorem original_native_fixed_score_factorial_limit (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (h : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
        (chosenAmbientWPLift W₀ g (n g)) (β g) h)
    (ha : 0 < a) (hab : a < b) (r : ℕ) :
    Tendsto (fun g => ∫⁻ X : M g, (Nat.descFactorial (Z g X) r : ℝ≥0∞) ∂μ g)
      atTop (𝓝 ((ENNReal.ofReal λ₀)^r)) := by
  cases r with
  | zero =>
      simp only [Nat.descFactorial_zero,Nat.cast_one,pow_zero]
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ≥0∞)) atTop (𝓝 1)).congr'
      filter_upwards [WP.Spectral.wpProbability_eventually_probability P G n
        ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)] with g hμ
      let : IsProbabilityMeasure (μ g) := hμ
      simp
  | succ r =>
      let s : Fin (r+1) → ℝ := fun _ => 0
      let t : Fin (r+1) → ℝ := fun _ => R
      let lo : Fin (r+1) → ℝ := fun _ => a
      let hi : Fin (r+1) → ℝ := fun _ => b
      let L g := (R:ℝ)*b/(denseEpsilon g (n g)*denseS P g (n g))
      have hL := subcubic_physical_waist_zero P n hn hsub R b
      have hε₀ : (0:ℝ) < 2*epsilon := by norm_num [epsilon]
      have hε₁ : (0:ℝ) < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
      have hDec := subcubic_cap_rectangle_moment_decomposition H T Col MI n hn hsub R b
        s t lo hi (fun _ => le_rfl) (fun _ => R.property) (fun _ => le_rfl) (fun _ => le_rfl)
      have hS := original_ordered_disjoint_cap_factorial_block_tendsto T MI n hn hsub r
        s t lo hi (fun _ => le_rfl) (fun _ => R.property) (fun _ => ha.le) (fun _ => hab)
      have hRest := remainderCapRectangleMoment_tendsto_zero T Col MI n hn hsub (r+1)
        s t lo hi R b a R.property (ha.trans hab).le ha (fun _ => le_rfl) (fun _ => R.property)
        (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      have hSum : Tendsto (fun g => disjointCapRectangleMoment T g (n g) (r+1) s t lo hi +
          remainderCapRectangleMoment H T g (n g) (r+1) s t lo hi) atTop (𝓝 (λ₀^(r+1))) := by
        simpa only [s,t,lo,hi,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero,
          Finset.prod_const,Finset.card_univ,Fintype.card_fin,add_zero] using hS.add hRest
      have hT := ENNReal.tendsto_ofReal hSum
      rw [ENNReal.ofReal_pow (by positivity : 0 ≤ λ₀)] at hT
      apply hT.congr'
      filter_upwards [hDec, hL.eventually_lt_const hε₀, hL.eventually_lt_const hε₁,
        eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
        with g hDec hW hW' hg hng
      have hD := dense_parameters_positive P g (n g) (by omega) hng
      have hBound (j : ↥(capScoreMarkIndices g (n g) (Ioc a b))) :
          capScoreRadius P g (n g) (j.val+2) R ≤ L g := by
        have hM : capMark g (n g) (j.val+2) ≤ b := by
          have hj := j.property
          simp only [capScoreMarkIndices,Finset.mem_filter] at hj
          exact hj.2.2
        have hρ : capScoreRadius P g (n g) (j.val+2) R =
            (R:ℝ)*capMark g (n g) (j.val+2)/(denseEpsilon g (n g)*denseS P g (n g)) := by
          unfold capScoreRadius capMark
          field_simp [hD.2.1.ne',hD.2.2.2.2.ne']
        rw [hρ]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM R.property)
          (mul_pos hD.2.1 hD.2.2.2.2).le
      have hLen (X : M g) (q : NativeScoreCapCandidates A hc T (β g) X R (Ioc a b)) :
          (A.model g (n g) X).curves.length (q.2.2.val.val 0) ≤ L g :=
        (q.2.2.val.property.2.2.2 0).trans (hBound q.1)
      have hBox (j : CapStarAllocation g (n g) (r+1) lo hi) (i : Fin (r+1)) :
          capStarScoreWindow P g (n g) (r+1) (fun l => (j l).val) s t i ⊆ Icc 0 (L g) := by
        intro x hx
        exact ⟨by simpa [s,capScoreRadius] using hx.1.le,hx.2.trans (hBound (j i))⟩
      have hEq := native_score_cap_falling_factorial_moment_eq A hc T (β g) R a b
        W₀ Slices MI Col (r:=r+1) hg hng (hLabels g _) (L g) hW hW' hLen hBox
      rw [←hDec.2]
      exact hEq.2.symm

include Slices MI Col in
/-- The P.3 trial catalogue itself has the original Poisson count for every
fixed score prefix and compact band of positive marks. -/
theorem original_native_fixed_score_cap_poisson (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (h : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
        (chosenAmbientWPLift W₀ g (n g)) (β g) h)
    (ha : 0 < a) (hab : a < b) :
    LawConverges (fun g => μ g) (fun g (X : M g) (_ : Fin 1) => Z g X)
      (productPoissonMeasure (fun _ : Fin 1 => Real.toNNReal λ₀)) id := by
  apply factorial_moments_poisson_from_mixed_moments
  · exact WP.Spectral.wpProbability_eventually_probability P G n
      ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  · filter_upwards [eventually_ge_atTop (2:ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have h11 : (g,n g) ≠ (1,1) := fun h => by have h' := congrArg Prod.fst h; omega
    have h20 : (g,n g) ≠ (2,0) := fun h => by have h' := congrArg Prod.snd h; omega
    have hMeas := (native_score_cap_count_mean_eq A hc T (β g) W₀ Slices MI
      hs (by omega) (hLabels g hs) h11 h20 R (Ioc a b)).1
    refine (Measurable.of_eval fun i => ?_).aemeasurable
    exact (MeasurableEmbedding.natCast (α:=ℝ≥0∞)).measurable_comp_iff.mp hMeas
  · intro α
    simpa only [Fin.prod_univ_one,ENNReal.ofReal] using
      original_native_fixed_score_factorial_limit A hc T W₀ Slices MI Col n β R a b hn hsub hLabels ha hab (α 0)

private theorem native_poisson_lower_tail (q : ℝ≥0) (r : ℕ) :
    (poissonMeasure q).real (Iio r) =
      Real.exp (-(q:ℝ))*∑ k ∈ Finset.range r, (q:ℝ)^k/(k.factorial:ℝ) := by
  have hI : (Iio r : Set ℕ) = ⋃ k ∈ Finset.range r, {k} := by
    ext k
    simp
  rw [hI]
  have hMass : poissonMeasure q (⋃ k ∈ Finset.range r, {k}) =
      ∑ k ∈ Finset.range r, poissonMeasure q {k} := by
    apply measure_biUnion_finset
    · exact fun _ _ _ _ h => disjoint_singleton.mpr h
    · exact fun _ _ => measurableSet_singleton _
  rw [measureReal_def,hMass,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (poissonMeasure q).real {k} = _
  rw [poissonMeasure_real_singleton]
  ring

include Slices MI Col in
/-- The fixed score shortfall for the same native count converges to
the original Poisson lower tail at the compact-mark mean. -/
theorem original_native_fixed_score_cap_shortfall (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (h : WP.Stable g (n g)),
      WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀
        (chosenAmbientWPLift W₀ g (n g)) (β g) h)
    (ha : 0 < a) (hab : a < b) (r : ℕ) :
    Tendsto (fun g => (μ g) {X | Z g X < r}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-λ₀) * ∑ k ∈ Finset.range r, λ₀^k/(k.factorial:ℝ)))) := by
  let q := Real.toNNReal λ₀
  have hq : (q:ℝ) = λ₀ := Real.coe_toNNReal _ (by positivity)
  let S : Set (Fin 1 → ℕ) := {x | x 0 < r}
  let f₀ := S.indicator (1 : (Fin 1 → ℕ) → ℝ)
  let f := BoundedContinuousFunction.ofNormedAddCommGroup f₀ continuous_of_discreteTopology 1
    (fun x => by dsimp [f₀]; rw [indicator_apply]; split_ifs <;> norm_num)
  have hT := original_native_fixed_score_cap_poisson A hc T W₀ Slices MI Col n β R a b
    hn hsub hLabels ha hab f
  have hLim : (∫ x : Fin 1 → ℕ, f x ∂productPoissonMeasure (fun _ => q)) =
      Real.exp (-λ₀) * ∑ k ∈ Finset.range r, λ₀^k/(k.factorial:ℝ) := by
    have hEval := (measurePreserving_eval (fun _ : Fin 1 => poissonMeasure q) (0 : Fin 1)).hasLaw.integral_comp
      ((measurable_const.indicator (measurableSet_Iio : MeasurableSet (Iio r))).aestronglyMeasurable :
        AEStronglyMeasurable ((Iio r).indicator (1 : ℕ → ℝ)) (poissonMeasure q))
    change (∫ x : Fin 1 → ℕ, (Iio r).indicator (1 : ℕ → ℝ) (x 0) ∂productPoissonMeasure (fun _ => q)) = _
    change (∫ x : Fin 1 → ℕ, (Iio r).indicator (1 : ℕ → ℝ) (x 0) ∂productPoissonMeasure (fun _ => q)) =
      ∫ j : ℕ, (Iio r).indicator (1 : ℕ → ℝ) j ∂poissonMeasure q at hEval
    rw [hEval,integral_indicator_one measurableSet_Iio,native_poisson_lower_tail,hq]
  have hEvent : ∀ᶠ g in atTop, (∫ X : M g, f (fun _ => Z g X) ∂μ g) =
      (μ g).real {X | Z g X < r} := by
    filter_upwards [eventually_ge_atTop (2:ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    let E : Set (M g) := {X | Z g X < r}
    change (∫ X, E.indicator 1 X ∂μ g) = _
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have h11 : (g,n g) ≠ (1,1) := fun h => by have h' := congrArg Prod.fst h; omega
    have h20 : (g,n g) ≠ (2,0) := fun h => by have h' := congrArg Prod.snd h; omega
    have hM₀ := (native_score_cap_count_mean_eq A hc T (β g) W₀ Slices MI
      hs (by omega) (hLabels g hs) h11 h20 R (Ioc a b)).1
    have hM : Measurable (fun X : M g => Z g X) := by
      exact (MeasurableEmbedding.natCast (α:=ℝ≥0∞)).measurable_comp_iff.mp hM₀
    exact integral_indicator_one (measurableSet_lt hM measurable_const)
  change Tendsto (fun g => ∫ X : M g, f (fun _ => Z g X) ∂μ g) atTop
    (𝓝 (∫ x : Fin 1 → ℕ, f x ∂productPoissonMeasure (fun _ => q))) at hT
  rw [hLim] at hT
  apply (ENNReal.tendsto_ofReal (hT.congr' hEvent)).congr'
  filter_upwards [] with g
  let : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end WP.V5.DenseCapCount
