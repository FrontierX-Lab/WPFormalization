import Papers.WP.Proof.Geometry.ActualUnitCuspProjectedQuantization
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology

/-! Actual compact projected GHP class as a limit of Borel rounded
anchor metrics and the original projected partition weights. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Stage1
open WP.Geometry.HyperbolicModel hiding OrbitSurface
open WP.Geometry.HyperbolicCusps
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper

local instance projectedClassDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance projectedClassFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private abbrev ProjectedClassOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- The original rooted compact projected-area window on any measurable
effective-group family with its original measurable root is Borel. The shapes are recovered
from the closed core and the original area is pushed by the actual
vertical projection. -/
theorem measurable_actual_projectedUnitWindow {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (root : A → ℍ) (hRootMeas : Measurable root) :
    ∃ (P : ∀ a, ParabolicCuspClass (l a).group → SL(2,ℝ))
      (T : ∀ a, ProjectedClassOrbitSurface (l a).group → ProjectedClassOrbitSurface (l a).group)
      (hC : ∀ a, IsClosed (range (T a)))
      (hLocal : ∀ a, IsLocallyFiniteMeasure ((area (l a).group).map (T a))),
      (∀ a, Measurable (T a)) ∧ (∀ a, IsUnitCuspProjector (l a).group (T a)) ∧
      (∀ a, Measure.map (T a) (area (l a).group) = (area (l a).group).restrict (range (T a)) +
        Measure.sum (fun c => physicalHorocycleArclength (l a).group (P a c) 1 1 (by norm_num))) ∧
      ∀ R : ℝ≥0, Measurable (fun a => toCompactGHP
        (compactProjectedUnitWindow (l a).group (T a) (hC a) (hLocal a)
          (projection (l a).group (root a)) R)) := by
  classical
  obtain ⟨P,T,hT,hArea,hDist⟩ := exists_measurable_actual_unit_cusp_foot_dist G hG l
  refine ⟨P,T,fun a => (hT a).2.1,fun a => (hT a).2.2.1,fun a => (hT a).1,fun a => (hT a).2.2.2.2,hArea,?_⟩
  intro R
  let hC (a : A) := (hT a).2.1
  let hLocal (a : A) := (hT a).2.2.1
  let π (a : A) := projection (l a).group
  let o (a : A) := π a (root a)
  let K (a : A) := closedBall (o a) (R : ℝ) ∩ (range (T a) ∪ {o a})
  let X (a : A) := compactProjectedUnitWindow (l a).group (T a) (hC a) (hLocal a) (o a) R
  let dep (q : A × ℍ) := infDist (π q.1 q.2) (range (T q.1))
  have hDep : Measurable dep := by
    let same (q : A × ℍ) : A × ℍ × ℍ := (q.1,q.2,q.2)
    have hSame : Measurable same := measurable_fst.prodMk (measurable_snd.prodMk measurable_snd)
    have he (q : A × ℍ) : dep q = dist (T q.1 (π q.1 q.2)) (π q.1 q.2) :=
      ((hT q.1).2.2.2.1 (π q.1 q.2)).trans (dist_comm _ _)
    have hD : Measurable ((fun q => dist (T q.1 (π q.1 q.2.1)) (π q.1 q.2.2)) ∘ same) :=
      hDist.comp hSame
    exact (funext he).symm ▸ hD
  have hApprox (ε : ℝ) (hε : 0 < ε) :
      ∃ F : A → CompactGHP, Measurable F ∧
      ∀ a δ, 0 < δ →
        (∀ y ∈ closedBall (o a) (R : ℝ), infDist y (range (T a)) < ε → infDist y (K a) < δ) →
        compactGHPDistance (toCompactGHP (X a)) (F a) ≤ 5*(ε+δ) := by
    obtain ⟨n,anchor,hAnchor,hRoot,hBall,hAccepted,hCover⟩ :=
      exists_measurable_old_anchors_projectedUnitWindow G l T hDep root hRootMeas R ε hε
    obtain ⟨assign,w,hW,hAssign,hNear,hMass⟩ :=
      measurable_projectedUnitWindow_anchor_weights G hG l T (fun a => (hT a).1)
        hC hLocal hDist root hRootMeas R ε anchor hAnchor hCover
    let η : ℝ := ε / ((n+1 : ℕ) : ℝ)
    let f (a : A) (i : Fin (n+1)) := π a (anchor a i)
    let D (a : A) := roundedDistanceMatrix (f a) ε hε
    let W (a : A) := roundedWeights (w a) η
    let Y (a : A) := finiteMeasuredBall n ε hε (D a) (W a) η
    have hD : Measurable D := by
      apply Measurable.subtype_mk
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      have ho : Measurable (fun a => orbitDistance (G a) (anchor a i) (anchor a j)) :=
        measurable_orbitDistance_of_measurable hG (hAnchor i) (hAnchor j)
      have he (a : A) : dist (f a i) (f a j) = orbitDistance (G a) (anchor a i) (anchor a j) := by
        change infDist (anchor a i) (MulAction.orbit (l a).group (anchor a j)) = _
        rw [WP.V5.Task2.CriticalMoving.Joint.lift_orbit (G a) (l a)]
        rfl
      change Measurable (fun a => ⌈dist (f a i) (f a j) / ε⌉₊ + if i = j then 0 else 1)
      simp_rw [he]
      exact (Nat.ceil_mono.measurable.comp (ho.div_const ε)).add measurable_const
    have hF : Measurable (fun a => toCompactGHP (Y a)) :=
      (measurable_finiteMeasuredBall n ε hε η).comp (hD.prodMk (measurable_roundedWeights hW η))
    refine ⟨fun a => toCompactGHP (Y a),hF,?_⟩
    intro a δ hδ hSlack
    let _ : IsFiniteMeasure (w a) := by
      rw [hMass a]
      exact Measure.isFiniteMeasure_map _ _
    have hf0 : f a 0 = o a := congrArg (π a) (hRoot a)
    have hK0 : o a ∈ K a := ⟨mem_closedBall_self R.property,Or.inr rfl⟩
    have hApproxAnchor (i : Fin (n+1)) : ∃ x : X a, dist (f a i) x.val < δ := by
      rcases hAccepted a i with he | he
      · exact ⟨(X a).root,by change dist (π a (anchor a i)) (π a (root a)) < δ; simpa [he] using hδ⟩
      · have hfBall : f a i ∈ closedBall (o a) (R : ℝ) :=
          mem_closedBall.mpr ((dist_projection_le (l a).group (anchor a i) (root a)).trans
            (mem_closedBall.mp (hBall a i)))
        obtain ⟨x,hx,hd⟩ := (infDist_lt_iff ⟨o a,hK0⟩).mp (hSlack (f a i) hfBall he)
        exact ⟨⟨x,hx⟩,hd⟩
    choose b hb using hApproxAnchor
    let u (i : Fin (n+1)) : X a := if i = 0 then (X a).root else b i
    have hu (i : Fin (n+1)) : dist (f a i) (u i).val < δ := by
      by_cases hi : i = 0
      · subst i
        rw [show u 0 = (X a).root from ite_eq_left rfl, hf0]
        change dist (o a) (o a) < δ
        simpa only [dist_self] using hδ
      · rw [show u i = b i from ite_eq_right hi]
        exact hb i
    change compactGHPDistance (toCompactGHP (X a)) (toCompactGHP (Y a)) ≤ 5*(ε+δ)
    have hClassDistance : compactGHPDistance (toCompactGHP (X a)) (toCompactGHP (Y a)) =
        compactGHP (X a).toPointedMeasured (Y a).toPointedMeasured :=
      CompactGHPQuotient.representative_inf_eq (X a) (Y a)
    rw [hClassDistance]
    refine compactGHP_le_of_label_approximation (X a) (Y a) (X a).measure id (assign a) u id 0
      (add_pos hε hδ) (by simp [u]) rfl ?_ Function.surjective_id Function.surjective_id ?_
      measurable_id (hAssign a) Measure.map_id ?_
    · intro i j
      have h₁ : |dist (u i).val (u j).val - dist (f a i) (f a j)| ≤ 2*δ := by
        have h1 := dist_triangle4 (u i).val (f a i) (f a j) (u j).val
        have h2 := dist_triangle4 (f a i) (u i).val (u j).val (f a j)
        rw [dist_comm (u i).val (f a i)] at h1
        rw [dist_comm (u j).val (f a j)] at h2
        exact abs_le.mpr ⟨by linarith [hu i,hu j],by linarith [hu i,hu j]⟩
      have h₂ := abs_dist_sub_roundedDistanceMatrix (f a) ε hε i j
      change |dist (u i).val (u j).val - ε * ((D a).val i j : ℝ)| ≤ 2*(ε+δ)
      calc
        _ ≤ |dist (u i).val (u j).val - dist (f a i) (f a j)| +
            |dist (f a i) (f a j) - ε * ((D a).val i j : ℝ)| := abs_sub_le _ _ _
        _ ≤ 2*δ + 2*ε := add_le_add h₁ h₂
        _ = _ := by ring
    · intro x
      change dist x.val (u (assign a x)).val ≤ ε + δ
      exact (dist_triangle _ (f a (assign a x)) _).trans (add_le_add (hNear a x).le (hu _).le)
    · intro s _
      change finiteWeightMeasure (W a) η s ≤ ((X a).measure.map (assign a)) s ∧
        ((X a).measure.map (assign a)) s ≤ finiteWeightMeasure (W a) η s + ENNReal.ofReal (ε+δ)
      rw [←hMass a]
      have hs := roundedMeasure_comparison_totalMesh (w a) hε s
      exact ⟨hs.1,hs.2.trans (by gcongr; exact le_add_of_nonneg_right hδ.le)⟩
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF hNear using fun n => hApprox (ε n) (hε n)
  let _ : MetricSpace CompactGHP := compactClassMetric
  apply measurable_of_tendsto_metrizable (f := F) hF
  rw [tendsto_pi_nhds]
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  rw [Metric.tendsto_nhds]
  intro ρ hρ
  let δ := ρ/20
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s,hs,hS⟩ := projected_window_near_core_in_old_ball (o a) (R : ℝ) (range (T a))
    (hC a) ⟨T a (o a),mem_range_self _⟩ δ hδ
  filter_upwards [hε0.eventually (Iio_mem_nhds (lt_min hs hδ))] with n hn
  have hBall := hNear n a δ hδ (fun y hy hSmall => hS y hy (hSmall.trans (hn.trans_le (min_le_left _ _))))
  have hεlt : ε n < δ := hn.trans_le (min_le_right _ _)
  have hDist0 : 0 ≤ compactGHPDistance (toCompactGHP (X a)) (F n a) := by
    rw [←compactClassMetric_dist]
    exact dist_nonneg
  rw [Real.dist_eq,sub_zero,dist_comm (F n a),compactClassMetric_dist,abs_of_nonneg hDist0]
  exact hBall.trans_lt (by dsimp [δ] at hεlt ⊢; linarith)

end WP.V5.Spectral.ActualFilledNormal
