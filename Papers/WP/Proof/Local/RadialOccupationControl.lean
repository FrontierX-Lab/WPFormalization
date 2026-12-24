import Papers.WP.Proof.Local.RadialProjectedPair
import Papers.WP.Proof.Local.RadialEmpiricalDensity

/-! Reduce a pathwise label density to the small-ball bound for one uniform label. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open SignedPlaneTree OddBridge LimitComparison Boltzmann
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC
open Measure
open ProbabilityTheory Metric
open scoped ENNReal NNReal

def clockMass (a : ℝ) (p : RealCode × I) : ℝ≥0∞ :=
  volume {t : I | p.1.2 t - p.1.2 p.2 ∈ closedBall (0 : ℝ) a}

theorem measurable_clockMass (a : ℝ) : Measurable (clockMass a) := by
  have h : Continuous (fun y : (RealCode × I) × I => y.1.1.2 y.2 - y.1.1.2 y.1.2) := by
    fun_prop
  exact measurable_measure_prodMk_left (ν := (volume : Measure I))
    (h.measurable measurableSet_closedBall)

theorem clockMass_eq (a : ℝ) (p : RealCode × I) :
    clockMass a p = ((volume : Measure I).map (fun t : I => p.1.2 t))
      (closedBall (p.1.2 p.2) a) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_closedBall]
  unfold clockMass
  congr 1
  ext t
  simp only [mem_ofPred_eq, mem_preimage, mem_closedBall, Real.dist_eq, sub_zero]

def uniformHead (p : RealCode × I) : ℝ := p.1.2 p.2

theorem measurable_uniformHead : Measurable uniformHead :=
  (show Continuous uniformHead by unfold uniformHead; fun_prop).measurable

theorem average_clockMass (a : ℝ) :
    let P := normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)
    (∫⁻ p, clockMass a p ∂P) = (P.map uniformHead) (closedBall 0 a) := by
  intro P
  let μ := normalizedFiniteSnakeLaw.toMeasure
  let S := closedBall (0 : ℝ) a
  rw [lintegral_prod_symm _ (measurable_clockMass a).aemeasurable]
  have he (r : I) : (∫⁻ w, clockMass a (w, r) ∂μ) = (P.map uniformHead) S := by
    let f (p : RealCode × I) := p.1.2 p.2 - p.1.2 r
    have hf : Measurable f := (show Continuous f by unfold f; fun_prop).measurable
    let R := Prod.map (recodeUnitFiniteSnake r) (@id I)
    let T := Prod.map (@id RealCode) (finiteContourRotate r)
    have hR : MeasurePreserving R P P :=
      (show MeasurePreserving (recodeUnitFiniteSnake r) μ μ from
        ⟨measurable_recodeUnitFiniteSnake r, normalizedFiniteSnakeLaw_recode_law r⟩).prod
        (MeasurePreserving.id (volume : Measure I))
    have hT : MeasurePreserving T P P :=
      (MeasurePreserving.id μ).prod (measurePreserving_finiteContourRotate r)
    have hrot : f ∘ T =ᵐ[P] uniformHead ∘ R := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
        normalizedFiniteSnakeLaw_ae_root_labels] with p hp
      change p.1.2 (finiteContourRotate r p.2) - p.1.2 r =
        recodeUnitContourLabels r p.1.2 p.2
      rw [recodeUnitContourLabels_apply_mem r p.2 _ (hp.2.trans hp.1.symm),
        rotatedUnitContourLabels_apply]
      rfl
    have hmap : P.map f = P.map uniformHead := by
      calc
        _ = (P.map T).map f := by rw [hT.map_eq]
        _ = (P.map R).map uniformHead := by
          rw [Measure.map_map hf hT.measurable,
            Measure.map_map measurable_uniformHead hR.measurable]
          exact Measure.map_congr hrot
        _ = _ := by rw [hR.map_eq]
    rw [← hmap, Measure.map_apply hf measurableSet_closedBall,
      Measure.prod_apply (hf measurableSet_closedBall)]
    rfl
  exact (lintegral_congr he).trans (by rw [lintegral_const, measure_univ, mul_one])

/-- A density bound on a single label implies absolute continuity for almost every
realization of the occupation measure, simultaneously for all Lebesgue-null sets. -/
theorem occupation_ac_of_head_bound {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ a : ℝ, 0 < a →
      ((normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)).map uniformHead)
        (closedBall 0 a) ≤ K * ENNReal.ofReal (2*a)) :
    ∀ᵐ w ∂normalizedFiniteSnakeLaw.toMeasure,
      (volume : Measure I).map (fun t => w.2 t) ≪ (volume : Measure ℝ) := by
  let P := normalizedFiniteSnakeLaw.toMeasure.prod (volume : Measure I)
  let F (n : ℕ) (p : RealCode × I) :=
    clockMass (meshWidth n) p / ENNReal.ofReal (2 * meshWidth n)
  have hF (n : ℕ) : Measurable (F n) := (measurable_clockMass _).div measurable_const
  have hB (n : ℕ) : (∫⁻ p, F n p ∂P) ≤ K := by
    simp only [F, div_eq_mul_inv, lintegral_mul_const _ (measurable_clockMass _)]
    apply ENNReal.div_le_of_le_mul
    exact (average_clockMass (meshWidth n)).trans_le (h _ (meshWidth_pos n))
  filter_upwards [Measure.ae_ae_of_ae_prod (finite_liminf_ae P F hF hK hB)] with w hw
  refine occupation_ac_of_lower_density volume _ (by fun_prop) ?_
  simp only [F, clockMass_eq] at hw
  exact hw

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
