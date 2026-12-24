import Papers.WP.Proof.Geometry.MeasuredGHPPolish.ProperBallLimits
import Papers.WP.Proof.Geometry.MeasuredGHPPolish.LimitMidpoints
import Papers.WP.Proof.Geometry.MeasuredGHPPolish.Separability

/-! Completeness of the original approximate-midpoint subspace of the
proper rooted measured local GHP quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter TopologicalSpace
open scoped NNReal Topology

namespace WP.V5.MeasuredGeometry.PolishConstruction

open CompactGlobal

private theorem approximateMidpoints_of_compatible_ball_limits
    (X : ℕ → ProperPointedMeasured) (hX : ∀ n, ApproximateMidpoints (X n).toPointedMeasured)
    (P : ProperPointedMeasured) (Y : ℕ → CompactPointedMeasured) (R r : ℕ → ℝ≥0)
    (hR : Tendsto (fun n => (r n : ℝ)) atTop atTop) (hrR : ∀ k, r k ≤ R k)
    (hY : ∀ k, Tendsto (fun n => compactGHP ((X n).closedBall (R k)).toPointedMeasured
      (Y k).toPointedMeasured) atTop (𝓝 0))
    (hP : ∀ k, RootedMeasuredIsometry ((Y k).toProper.closedBall (r k)).toPointedMeasured
      (P.closedBall (r k)).toPointedMeasured) : ApproximateMidpoints P.toPointedMeasured := by
  intro x y ε hε
  obtain ⟨k, hk⟩ := (hR.eventually_gt_atTop (2 * (dist x P.root + dist y P.root) + 2)).exists
  have hx : x ∈ closedBall P.root (r k : ℝ) := by
    change dist x P.root ≤ _
    linarith [dist_nonneg (x := x) (y := P.root), dist_nonneg (x := y) (y := P.root)]
  have hy : y ∈ closedBall P.root (r k : ℝ) := by
    change dist y P.root ≤ _
    linarith [dist_nonneg (x := x) (y := P.root), dist_nonneg (x := y) (y := P.root)]
  let A := (Y k).toProper.closedBall (r k)
  let B := P.closedBall (r k)
  obtain ⟨e, he, _⟩ := hP k
  let i : B → P := Subtype.val
  have hi : Isometry i := isometry_subtype_coe
  let e' : A → P := fun a => i (e a)
  have he' : Isometry e' := hi.comp e.isometry
  have he'root : e' A.root = P.root := congrArg i he
  let a : A := e.symm ⟨x, hx⟩
  let b : A := e.symm ⟨y, hy⟩
  have ea : e' a = x := congrArg i (e.apply_symm_apply ⟨x, hx⟩)
  have eb : e' b = y := congrArg i (e.apply_symm_apply ⟨y, hy⟩)
  have hRoom : 2 * (dist a.val (Y k).root + dist b.val (Y k).root) + 2 < (r k : ℝ) := by
    change 2 * (dist a A.root + dist b A.root) + 2 < _
    simpa only [← ea, ← eb, ← he'root, he'.dist_eq] using hk
  obtain ⟨z, hz, hMid⟩ := exists_interior_approximate_midpoint_of_ball_limit
    X hX (Y k) (R k) (r k) (hrR k) (hY k) a.val b.val hRoom ε hε
  let c : A := ⟨z, hz⟩
  refine ⟨e' c, ?_⟩
  change |2 * dist a c - dist a b| + |2 * dist b c - dist a b| ≤ ε at hMid
  simpa only [← ea, ← eb, he'.dist_eq] using hMid

/-- The induced metric of the original proper length subspace is complete. -/
theorem properLengthGHP_complete :
    letI := properClassMetric
    CompleteSpace ProperLengthGHP := by
  let : MetricSpace ProperGHP := properClassMetric
  let d (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  refine Metric.complete_of_convergent_controlled_sequences d (fun n => by dsimp [d]; positivity)
    (fun u hu => ?_)
  choose X hX hLen using fun n => (u n).property
  have hAdjacent (n : ℕ) : localGHP (X n) (X (n + 1)) ≤ d n := by
    have hn := (hu n n (n + 1) le_rfl (Nat.le_succ _)).le
    change localGHPDistance (u n).val (u (n + 1)).val ≤ d n at hn
    rw [← hX n, ← hX (n + 1)] at hn
    exact (ProperZero.properGHP_representative_inf_eq (X n) (X (n + 1))) ▸ hn
  obtain ⟨P, Y, R, r, hr, hrR, hY, hP, hLocal⟩ :=
    exists_proper_limit_of_controlled_cauchy X hAdjacent
  have hPMid := approximateMidpoints_of_compatible_ball_limits X hLen P Y R r hr hrR hY hP
  let p : ProperLengthGHP := ⟨toProperGHP P, P, rfl, hPMid⟩
  refine ⟨p, (tendsto_iff_dist_tendsto_zero).mpr ?_⟩
  apply hLocal.congr
  intro n
  change localGHP (X n) P = localGHPDistance (u n).val (toProperGHP P)
  rw [← hX n]
  exact (ProperZero.properGHP_representative_inf_eq (X n) P).symm

/-- The original length-space domain with the local GHP topology is Polish. -/
theorem properLengthGHP_polish : PolishSpace ProperLengthGHP := by
  let : MetricSpace ProperGHP := properClassMetric
  let : CompleteSpace ProperLengthGHP := properLengthGHP_complete
  let : SeparableSpace ProperLengthGHP := properLengthGHP_separable
  infer_instance

end WP.V5.MeasuredGeometry.PolishConstruction
