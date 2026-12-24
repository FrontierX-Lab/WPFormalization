import Papers.WP.Proof.Local.BallBorel.MeasuredBallProjection
import Papers.WP.Proof.Local.BallBorel.RoundedBallData
import Papers.WP.Proof.Geometry.CompactFiniteApproximation
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology

/-! Finite measured approximations of the original native PSL quotient ball
in its literal pointed compact GHP class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane NNReal ENNReal Topology

namespace WP.V5.Local.BallBorel

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper

/-- The actual compact quotient ball with any finite measure pushed forward
from the same fixed upstairs ball. The carrier, metric and root are unchanged. -/
def weightedQuotientBall (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (r : ℝ≥0)
    (μ : Measure (closedBall UpperHalfPlane.I (r : ℝ))) (hμ : IsFiniteMeasure μ) :
    CompactPointedMeasured := by
  let : IsFiniteMeasure μ := hμ
  let X := (quotientPointed C Γ).closedBall r
  exact { X with measure := μ.map (projectClosedBall C Γ r), finite := inferInstance }

set_option maxHeartbeats 700000 in
private theorem exists_measurable_weightedBallApproximation {α : Type*} [MeasurableSpace α]
    (C : QuotientClassicalGeometry) (r : ℝ≥0) (groupAt : α → SurfaceGroup)
    (hGroup : Measurable groupAt) (μ : α → Measure (closedBall UpperHalfPlane.I (r : ℝ)))
    (hμ : Measurable μ) (hfinite : ∀ a, IsFiniteMeasure (μ a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : α → CompactGHP, Measurable F ∧ ∀ a,
      compactGHPDistance (toCompactGHP (weightedQuotientBall C (groupAt a) r (μ a) (hfinite a)))
        (F a) ≤ 5*ε := by
  obtain ⟨n, centers, assign, hRoot, hAssign, hNear⟩ := exists_closedBall_finite_net r hε
  let η : ℝ := ε / ((n+1 : ℕ) : ℝ)
  let X (a : α) := weightedQuotientBall C (groupAt a) r (μ a) (hfinite a)
  let f (a : α) (i : Fin (n+1)) : X a := projectClosedBall C (groupAt a) r (centers i)
  let ν (a : α) := (μ a).map assign
  let d (a : α) := roundedDistanceMatrix (f a) ε hε
  let w (a : α) := roundedWeights (ν a) η
  let Y (a : α) := finiteMeasuredBall n ε hε (d a) (w a) η
  have hd : Measurable d := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hdij : Measurable (fun a : α => orbitDistance (groupAt a) (centers i).val (centers j).val) :=
      measurable_orbitDistance_of_measurable hGroup measurable_const measurable_const
    change Measurable (fun a : α => ⌈dist (f a i) (f a j) / ε⌉₊ + if i = j then 0 else 1)
    have hDistance (a : α) :
        dist (f a i) (f a j) = orbitDistance (groupAt a) (centers i).val (centers j).val :=
      dist_projectClosedBall C (groupAt a) r (centers i) (centers j)
    simp_rw [hDistance]
    exact (Nat.ceil_mono.measurable.comp (hdij.div_const ε)).add
      (measurable_const (a := if i = j then 0 else 1))
  have hν : Measurable ν := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [ν, Measure.map_apply hAssign hs]
    exact (Measure.measurable_coe (hAssign hs)).comp hμ
  have hw : Measurable w := measurable_roundedWeights hν η
  have hF : Measurable (fun a : α => toCompactGHP (Y a)) :=
    (measurable_finiteMeasuredBall n ε hε η).comp (hd.prodMk hw)
  refine ⟨fun a => toCompactGHP (Y a), hF, ?_⟩
  intro a
  let Γ := groupAt a
  let : IsFiniteMeasure (μ a) := hfinite a
  change compactGHPDistance (toCompactGHP (X a)) (toCompactGHP (Y a)) ≤ 5*ε
  have hBridge : compactGHPDistance (toCompactGHP (X a)) (toCompactGHP (Y a)) =
      compactGHP (X a).toPointedMeasured (Y a).toPointedMeasured :=
    CompactGHPQuotient.representative_inf_eq (X a) (Y a)
  rw [hBridge]
  let u := projectClosedBall C Γ r
  let g : Fin (n+1) → Y a := id
  refine compactGHP_le_of_label_approximation (X a) (Y a) (μ a)
    u assign (f a) g 0 hε ?_ rfl ?_ (projectClosedBall_surjective C Γ r)
    Function.surjective_id ?_ (measurable_projectClosedBall C Γ r) hAssign
    rfl ?_
  · change projectClosedBall C Γ r (centers 0) = (X a).root
    rw [hRoot, projectClosedBall_root]
    rfl
  · intro i j
    exact abs_dist_sub_roundedDistanceMatrix (f a) ε hε i j
  · intro z
    exact (dist_projectClosedBall_le C Γ r z _).trans (hNear z).le
  · intro s _
    change finiteWeightMeasure (w a) η s ≤ ν a s ∧
      ν a s ≤ finiteWeightMeasure (w a) η s + ENNReal.ofReal ε
    exact roundedMeasure_comparison_totalMesh (ν a) hε s

/-- Borel evaluation on the actual compact quotient ball for every measurable
family of finite measures on the fixed upstairs carrier. -/
theorem measurable_weightedQuotientBall {α : Type*} [MeasurableSpace α]
    (C : QuotientClassicalGeometry) (r : ℝ≥0) (groupAt : α → SurfaceGroup)
    (hGroup : Measurable groupAt) (μ : α → Measure (closedBall UpperHalfPlane.I (r : ℝ)))
    (hμ : Measurable μ) (hfinite : ∀ a, IsFiniteMeasure (μ a)) :
    Measurable (fun a => toCompactGHP (weightedQuotientBall C (groupAt a) r (μ a) (hfinite a))) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  choose F hF hBound using fun n => exists_measurable_weightedBallApproximation C r groupAt hGroup μ hμ hfinite (hε n)
  let : MetricSpace CompactGHP := compactClassMetric
  apply measurable_of_tendsto_metrizable (f := F) hF
  rw [tendsto_pi_nhds]
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hLim : Tendsto (fun n : ℕ => 5 * ε n) atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (5 : ℝ)
  apply squeeze_zero (fun _ => dist_nonneg) _ hLim
  intro n
  rw [dist_comm, compactClassMetric_dist]
  exact hBound n a

/-- The original Dirichlet area pushforward gives the original compact ball. -/
theorem weightedQuotientBall_dirichletArea (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (r : ℝ≥0) :
    toCompactGHP (weightedQuotientBall C Γ r (dirichletBallArea Γ r) inferInstance) =
      quotientBall C Γ r := by
  apply Quot.sound
  refine ⟨IsometryEquiv.refl _, rfl, ?_⟩
  change ((dirichletBallArea Γ r).map (projectClosedBall C Γ r)).map id =
    ((quotientPointed C Γ).closedBall r).measure
  rw [Measure.map_id]
  exact map_dirichletBallArea_projectClosedBall C Γ r

/-- The same finite approximation with the original Dirichlet area. -/
theorem exists_measurable_finiteBallApproximation (C : QuotientClassicalGeometry) (r : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : SurfaceGroup → CompactGHP, Measurable F ∧
      ∀ Γ, compactGHPDistance (quotientBall C Γ r) (F Γ) ≤ 5*ε := by
  obtain ⟨F, hF, hBound⟩ := exists_measurable_weightedBallApproximation C r id measurable_id
    (fun Γ => dirichletBallArea Γ r) (measurable_dirichletBallArea r) (fun _ => inferInstance) hε
  refine ⟨F, hF, ?_⟩
  simpa only [id_eq, weightedQuotientBall_dirichletArea] using hBound

/-- Borel evaluation of the original measured quotient ball in its native PSL group. -/
theorem measurable_quotientBall_proved (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    Measurable (fun Γ : SurfaceGroup => quotientBall C Γ r) := by
  have h := measurable_weightedQuotientBall C r id measurable_id
    (fun Γ => dirichletBallArea Γ r) (measurable_dirichletBallArea r) (fun _ => inferInstance)
  simpa only [id_eq, weightedQuotientBall_dirichletArea] using h

end WP.V5.Local.BallBorel
