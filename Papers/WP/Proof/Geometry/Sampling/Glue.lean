import Papers.WP.Proof.Geometry.Sampling.Matrix

/-! A common space joining every marked sample, including the distinguished root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

theorem couple_centers (X Y : PolishPointedProbability) {k : ℕ} (p : Fin k → X)
    (q : Fin k → Y) {r : ℝ} (hr : 0 < r)
    (hd : dist (finiteSampleMatrix X k p) (finiteSampleMatrix Y k q) ≤ 2 * r) :
    ∃ m : MetricSpace (X ⊕ Y),
      CompatibleSumMetric X.toPointedMeasured Y.toPointedMeasured m ∧
      (let _ : MetricSpace (X ⊕ Y) := m
       dist (Sum.inl X.root) (Sum.inr Y.root) = r ∧
       ∀ i, dist (Sum.inl (p i)) (Sum.inr (q i)) = r) := by
  let a := fun i : Option (Fin k) => i.elim X.root p
  let b := fun i : Option (Fin k) => i.elim Y.root q
  have h (i j) : |dist (a i) (a j) - dist (b i) (b j)| ≤ 2 * r := by
    have he := (dist_pi_le_iff (by positivity : 0 ≤ 2 * r)).mp hd (i,j)
    rw [Real.dist_eq] at he
    exact he
  let m := glueMetricApprox a b r hr h
  let _ : MetricSpace (X ⊕ Y) := m
  refine ⟨m, ⟨?_, ?_⟩, glueDist_glued_points a b r none,
    fun i => glueDist_glued_points a b r (some i)⟩
  · exact Isometry.of_dist_eq (fun _ _ => rfl)
  · exact Isometry.of_dist_eq (fun _ _ => rfl)

end WP.V5.MeasuredGeometry.Sampling
