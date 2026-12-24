import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueTails
import Papers.WP.Proof.Probability.V5PointMeasureStatements
import Papers.WP.Proof.Probability.PoissonVoidProbability
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open Set Filter MeasureTheory ProbabilityTheory WP.Probability WP.V5.Spectral.HeckeScalarProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.SharpCountMatching
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open scoped ENNReal NNReal Topology
namespace WP.V5.Stage1.LiteralCutTransplant

private def closedTailCdfTest (j : ℕ) : BoundedContinuousFunction (Fin 1 → ℝ≥0∞) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min 1 (max 0 ((j:ℝ)-(min (j:ℝ≥0∞) (z 0)).toReal)),by
      apply continuous_const.min
      apply continuous_const.max
      apply continuous_const.sub
      apply continuous_iff_continuousAt.mpr
      intro z
      have hTop : min (j:ℝ≥0∞) (z 0) ≠ ∞ :=
        ne_of_lt ((min_le_left _ _).trans_lt (ENNReal.natCast_lt_top j))
      have hMin : ContinuousAt (fun b : Fin 1 → ℝ≥0∞ => min (j:ℝ≥0∞) (b 0)) z :=
        (continuous_const.min (continuous_apply 0)).continuousAt
      exact ContinuousAt.comp (f:=fun b : Fin 1 → ℝ≥0∞ => min (j:ℝ≥0∞) (b 0))
        (g:=ENNReal.toReal) (x:=z) (ENNReal.continuousAt_toReal hTop) hMin⟩ 1 (by
        intro x y
        change dist (min 1 (max 0 ((j:ℝ)-(min (j:ℝ≥0∞) (x 0)).toReal)))
          (min 1 (max 0 ((j:ℝ)-(min (j:ℝ≥0∞) (y 0)).toReal))) ≤ 1
        rw [Real.dist_eq,abs_le]
        constructor <;> linarith [
          min_le_left (1:ℝ) (max 0 ((j:ℝ)-(min (j:ℝ≥0∞) (x 0)).toReal)),
          min_le_left (1:ℝ) (max 0 ((j:ℝ)-(min (j:ℝ≥0∞) (y 0)).toReal)),
          le_min (zero_le_one' ℝ) (le_max_left 0 ((j:ℝ)-(min (j:ℝ≥0∞) (x 0)).toReal)),
          le_min (zero_le_one' ℝ) (le_max_left 0 ((j:ℝ)-(min (j:ℝ≥0∞) (y 0)).toReal))])

private theorem closedTailCdfTest_cast (j k : ℕ) :
    closedTailCdfTest j (fun _ => (k:ℝ≥0∞)) = if k<j then 1 else 0 := by
  change min 1 (max 0 ((j:ℝ)-(min (j:ℝ≥0∞) (k:ℝ≥0∞)).toReal)) = _
  by_cases h : k<j
  · have hj : (k:ℝ≥0∞) ≤ j := by exact_mod_cast h.le
    have hj1 : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_iff.mpr h
    have hm : 1 ≤ (j:ℝ)-k := by linarith
    rw [ite_eq_left h,min_eq_right hj,ENNReal.toReal_natCast,max_eq_right (zero_le_one.trans hm),min_eq_left hm]
  · have hj : (j:ℝ≥0∞) ≤ k := by exact_mod_cast le_of_not_gt h
    rw [ite_eq_right h,min_eq_left hj,ENNReal.toReal_natCast,sub_self,max_self,min_eq_right zero_le_one]

private theorem poisson_lower_count_real (r : ℝ≥0) (j : ℕ) :
    (poissonMeasure r).real (Iio j) = Real.exp (-(r:ℝ))*∑ k ∈ Finset.range j, (r:ℝ)^k/(k.factorial:ℝ) := by
  have hSets : (Iio j : Set ℕ) = ⋃ k ∈ Finset.range j, {k} := by
    ext k
    simp
  rw [hSets]
  have h : (poissonMeasure r) (⋃ k ∈ Finset.range j, {k}) = ∑ k ∈ Finset.range j, poissonMeasure r {k} := by
    apply measure_biUnion_finset
    · exact fun _ _ _ _ h => disjoint_singleton.mpr h
    · exact fun _ _ => measurableSet_singleton _
  rw [measureReal_def,h,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  change (poissonMeasure r).real {k} = _
  rw [poissonMeasure_real_singleton]
  ring

private def finiteCountCdfTest {d : ℕ} (i : Fin d) (j : ℕ) :
    BoundedContinuousFunction (Fin d → ℕ) ℝ :=
  BoundedContinuousFunction.mkOfDiscrete
    (fun z : Fin d → ℕ => if z i < j then (1:ℝ) else 0) 1
    (by intro x y; split_ifs <;> norm_num)

private theorem integral_finiteCountCdfTest {d : ℕ} (i : Fin d) (j : ℕ)
    {Ω : Type u} [MeasurableSpace Ω] (ν : Measure Ω) {Y : Ω → Fin d → ℕ}
    (hY : Measurable Y) :
    (∫ ω, finiteCountCdfTest i j (Y ω) ∂ν) = ν.real {ω | Y ω i < j} := by
  have he : (fun ω => finiteCountCdfTest i j (Y ω)) =
      ({ω | Y ω i < j} : Set Ω).indicator (1 : Ω → ℝ) := by
    funext ω
    change (if Y ω i < j then (1:ℝ) else 0) = _
    simp only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]
  have hE : MeasurableSet {ω | Y ω i < j} :=
    measurableSet_lt ((measurable_pi_apply i).comp hY) measurable_const
  rw [he,integral_indicator_one hE]

/-- A coordinate of a discrete Poisson limit has the corresponding finite
lower-tail probability. -/
theorem product_poisson_lower_count_probability {d : ℕ} {Ω : ℕ → Type u}
    [∀ g, MeasurableSpace (Ω g)] (μ : ∀ g, Measure (Ω g))
    [∀ g, IsFiniteMeasure (μ g)]
    (X : ∀ g, Ω g → Fin d → ℕ) (rates : Fin d → ℝ≥0)
    (hMeas : ∀ᶠ g in atTop, Measurable (X g))
    (hLaw : LawConverges μ X (productPoissonMeasure rates) id)
    (i : Fin d) (j : ℕ) :
    Tendsto (fun g => μ g {ω | X g ω i < j}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(rates i:ℝ)) *
        ∑ k ∈ Finset.range j, (rates i:ℝ)^k / (k.factorial:ℝ)))) := by
  let f := finiteCountCdfTest i j
  have hlim : (∫ z, f z ∂productPoissonMeasure rates) =
      Real.exp (-(rates i:ℝ)) * ∑ k ∈ Finset.range j, (rates i:ℝ)^k / (k.factorial:ℝ) := by
    have hmp := measurePreserving_eval (fun k : Fin d => poissonMeasure (rates k)) i
    have hm : (productPoissonMeasure rates) {z | z i < j} = poissonMeasure (rates i) (Iio j) :=
      hmp.measure_preimage (measurableSet_Iio : MeasurableSet (Iio j)).nullMeasurableSet
    rw [show (∫ z, f z ∂productPoissonMeasure rates) =
      (productPoissonMeasure rates).real {z | z i < j} from
        integral_finiteCountCdfTest i j _ measurable_id,
      measureReal_def,hm,←measureReal_def,poisson_lower_count_real]
  have ht := hLaw f
  change Tendsto (fun g => ∫ ω, f (X g ω) ∂μ g) atTop
    (𝓝 (∫ z, f z ∂productPoissonMeasure rates)) at ht
  rw [hlim] at ht
  apply (ENNReal.tendsto_ofReal ht).congr'
  filter_upwards [hMeas] with g hg
  rw [show (∫ ω, f (X g ω) ∂μ g) = _ from integral_finiteCountCdfTest i j _ hg,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- For any fixed integer cutoff, the Poisson lower tail vanishes as its
mean tends to infinity. -/
theorem finite_poisson_lower_tail_tendsto_zero (j : ℕ) :
    Tendsto (fun r : ℝ=>Real.exp (-r)*∑ k ∈ Finset.range j,r^k/(k.factorial:ℝ)) atTop (𝓝 0) := by
  have hh (k : ℕ) : Tendsto (fun r : ℝ=>Real.exp (-r)*(r^k/(k.factorial:ℝ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (k.factorial:ℝ)
    rw [zero_div] at h
    apply h.congr'
    exact Eventually.of_forall fun r=>by ring
  simpa only [Finset.mul_sum,Finset.sum_const_zero] using
    (tendsto_finsetSum (Finset.range j) (fun k _=>hh k))

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The original finite-Poisson cumulative lower-tail probability following
Theorem 16.1, using the actual threshold counts with multiplicities. -/
theorem wp_actual_moving_edge_lower_tail_probability
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (j : ℕ) (a : ℝ) (ha : 0<a)
    (hJoint : LawConverges (fun g => wpProbability G g (n g))
      (fun g X (_ : Fin 1) => (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val})
      movingEdgePoissonLaw (fun (ξ : PointMeasure EdgeDeficit) (_ : Fin 1) => ξ.toMeasure {x : EdgeDeficit | a≤x.val})) :
    Tendsto (fun g=>wpProbability G g (n g) {X | movingSourcePrefixCount hG Q g (n g) a X<j}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(edgeIntensityConstant/a))*
        ∑ k ∈ Finset.range j,(edgeIntensityConstant/a)^k/(k.factorial:ℝ)))) := by
  let S : Set EdgeDeficit := {x | a≤x.val}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_subtype_coe
  let r := Real.toNNReal (edgeIntensityConstant/a)
  have hr : (r:ℝ) = edgeIntensityConstant/a := by
    apply Real.coe_toNNReal _
    unfold edgeIntensityConstant
    positivity
  let Wbin : Fin 1 → FiniteIntensityBorelWindow EdgeDeficit movingEdgeIntensity := fun _ =>
    ⟨S,hS,by change movingEdgeIntensity {x : EdgeDeficit | a≤x.val}<∞;
             rw [movingEdgeIntensity_upper_tail _ ha]; exact ENNReal.ofReal_lt_top⟩
  have hW : Pairwise (fun (i j : Fin 1) => Disjoint (Wbin i).carrier (Wbin j).carrier) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have hPPP := (poissonPointProcessLaw_allFinite_iff_relCompact EdgeDeficit movingEdgeIntensity
    movingEdgePoissonLaw).mpr movingEdgePoissonLaw_isPoisson 1 Wbin hW
  have hRate (i : Fin 1) : (movingEdgeIntensity (Wbin i).carrier).toNNReal=r := by
    change (movingEdgeIntensity {x : EdgeDeficit | a≤x.val}).toNNReal=r
    rw [movingEdgeIntensity_upper_tail _ ha,ENNReal.ofReal,ENNReal.toNNReal_coe]
  have hQ : (∫ ξ : PointMeasure EdgeDeficit, closedTailCdfTest j (fun _ => ξ.toMeasure S)
      ∂(movingEdgePoissonLaw : Measure _)) = Real.exp (-(edgeIntensityConstant/a))*
        ∑ k ∈ Finset.range j,(edgeIntensityConstant/a)^k/(k.factorial:ℝ) := by
    have hp := hPPP.integral_comp (closedTailCdfTest j).continuous.measurable.aestronglyMeasurable
    have hRate' : (movingEdgeIntensity S).toNNReal=r := hRate 0
    simp only [Function.comp_apply,Wbin,hRate'] at hp
    have hCast : Measurable (fun k : Fin 1 → ℕ => fun i => (k i:ℝ≥0∞)) :=
      Measurable.of_eval fun i => (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (measurable_pi_apply i)
    rw [hp,integral_map hCast.aemeasurable (closedTailCdfTest j).continuous.measurable.aestronglyMeasurable]
    have hE (k : Fin 1 → ℕ) : closedTailCdfTest j (fun i => (k i:ℝ≥0∞)) =
        (Iio j).indicator (1 : ℕ→ℝ) (k 0) := by
      rw [show (fun i => (k i:ℝ≥0∞)) = fun _ => (k 0:ℝ≥0∞) from funext fun i => by rw [Subsingleton.elim i 0]]
      rw [closedTailCdfTest_cast]
      simp only [Set.indicator,mem_Iio,Pi.one_apply]
    simp_rw [hE]
    have hEval := (measurePreserving_eval (fun _ : Fin 1 => poissonMeasure r) (0 : Fin 1)).hasLaw.integral_comp
      ((measurable_const.indicator (measurableSet_Iio : MeasurableSet (Iio j))).aestronglyMeasurable :
        AEStronglyMeasurable ((Iio j).indicator (1 : ℕ→ℝ)) (poissonMeasure r))
    simp only [Function.comp_apply,Function.eval] at hEval
    have hEval' :
        (∫ x : Fin 1 → ℕ, (Iio j).indicator (1 : ℕ→ℝ) (x 0) ∂productPoissonMeasure (fun _ => r)) =
          ∫ k : ℕ, (Iio j).indicator (1 : ℕ→ℝ) k ∂poissonMeasure r := hEval
    rw [hEval',integral_indicator_one measurableSet_Iio,poisson_lower_count_real,hr]
  have ht := hJoint (closedTailCdfTest j)
  change Tendsto (fun g => ∫ X, closedTailCdfTest j (fun _ => (movingSourceDeficitPoint hG Q g (n g) X).toMeasure S)
      ∂wpProbability G g (n g)) atTop (𝓝 (∫ ξ, closedTailCdfTest j (fun _ => ξ.toMeasure S)
        ∂(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)))) at ht
  rw [hQ] at ht
  apply (ENNReal.tendsto_ofReal ht).congr'
  filter_upwards [hPos,eventually_ge_atTop (2:ℕ)] with g hp hg
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let t := 1/4-a*(cuspScale g (n g))^2
  have hlt : t<1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hp))
  have he (X : G.Moduli g (n g) (fun _=>0)) :
      (movingSourceDeficitPoint hG Q g (n g) X).toMeasure S = (sourcePositiveCountNat W hG Q g (n g) t hlt X:ℝ≥0∞) :=
    (movingSourceDeficitPoint_upper_tail hG Q g (n g) hs hp a X).trans (sourcePositiveCountNat_cast W hG Q g (n g) t hlt X).symm
  simp_rw [he,closedTailCdfTest_cast]
  let U : Set (G.Moduli g (n g) (fun _=>0)) := {X | sourcePositiveCountNat W hG Q g (n g) t hlt X<j}
  have hU : MeasurableSet U := (measurableSet_lt (sourcePositiveCountNat_measurable W hG Q g (n g) t hlt) measurable_const)
  have hInd (X : G.Moduli g (n g) (fun _=>0)) :
      (if sourcePositiveCountNat W hG Q g (n g) t hlt X<j then (1:ℝ) else 0) = U.indicator (1 : G.Moduli g (n g) (fun _=>0) → ℝ) X := by
    by_cases h : sourcePositiveCountNat W hG Q g (n g) t hlt X<j <;> simp [U,h]
  simp_rw [hInd]
  rw [integral_indicator_one hU,measureReal_def,ENNReal.ofReal_toReal]
  · simp only [U,movingSourcePrefixCount,dite_eq_left hlt,t]
  · let _ := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    exact measure_ne_top _ _

end WP.V5.Stage1.LiteralCutTransplant
