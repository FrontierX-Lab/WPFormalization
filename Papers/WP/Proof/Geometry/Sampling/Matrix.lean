import Papers.WP.Proof.Geometry.Sampling.PiBound

/-! Comparison of actual marked distance matrices in a common metric space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

variable {V : Type} [MetricSpace V]

def matrix (v : V) (k : ℕ) (x : Fin k → V) : SampledMatrix k :=
  fun p => dist (p.1.elim v x) (p.2.elim v x)

theorem matrix_continuous (v : V) (k : ℕ) : Continuous (matrix v k) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp only [matrix, Option.elim_none, Option.elim_some]
  all_goals fun_prop

theorem matrix_close {x y : V} {k : ℕ} {u v : Fin k → V} {r : ℝ}
    (h : dist x y < r) (hu : dist u v < r) :
    dist (matrix x k u) (matrix y k v) < 2 * r := by
  have hr := dist_nonneg.trans_lt h
  have he (i : Option (Fin k)) : dist (i.elim x u) (i.elim y v) < r := by
    cases i with
    | none => exact h
    | some i => exact (dist_pi_lt_iff hr).mp hu i
  refine (dist_pi_lt_iff (by positivity : 0 < 2 * r)).mpr ?_
  rintro ⟨i,j⟩
  simp only [matrix, Real.dist_eq]
  rw [abs_lt]
  constructor
  · linarith only [he i, he j, dist_comm (i.elim x u) (i.elim y v),
      dist_triangle (i.elim y v) (i.elim x u) (j.elim y v),
      dist_triangle (i.elim x u) (j.elim x u) (j.elim y v)]
  · linarith only [he i, he j, dist_comm (j.elim x u) (j.elim y v),
      dist_triangle (i.elim x u) (i.elim y v) (j.elim x u),
      dist_triangle (i.elim y v) (j.elim y v) (j.elim x u)]

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem matrix_law (X : PolishPointedProbability) (k : ℕ) (i : X → V) (hi : Isometry i) :
    finiteSampleLaw X k =
      (sample (X.measure.map i) k).map (matrix (i X.root) k) := by
  have h : MeasurePreserving i X.measure (X.measure.map i) := ⟨hi.continuous.measurable,rfl⟩
  have hp := measurePreserving_pi (fun _ : Fin k => X.measure)
    (fun _ => X.measure.map i) (f := fun _ => i) (fun _ => h)
  unfold sample
  rw [← hp.map_eq, Measure.map_map (matrix_continuous _ _).measurable hp.measurable]
  unfold finiteSampleLaw
  congr 1
  ext u p
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [matrix, finiteSampleMatrix, hi.dist_eq]

theorem matrix_bound (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x y : V) {r : ℝ} (hxy : dist x y < r) (h : levyProkhorovDist μ ν < r) (k : ℕ) :
    levyProkhorovDist ((sample μ k).map (matrix x k)) ((sample ν k).map (matrix y k)) ≤
      2 * (((k : ℝ) + 1) * r) := by
  have hr := dist_nonneg.trans_lt hxy
  have hX := (matrix_continuous x k).measurable
  have hY := (matrix_continuous y k).measurable
  apply levyProkhorovDist_le_of_forall_le _ _ (by positivity)
  intro ε B he hB
  rw [Measure.map_apply hX hB, Measure.map_apply hY isOpen_thickening.measurableSet]
  refine (sample_bound μ ν hr h k _ (hX hB)).trans (add_le_add (measure_mono ?_)
    (ENNReal.ofReal_le_ofReal (by nlinarith [Nat.cast_nonneg (α := ℝ) k])))
  intro v hv
  obtain ⟨u, hu, hvu⟩ := mem_thickening_iff.mp hv
  have hy : dist y x < ((k : ℝ) + 1) * r := by
    rw [dist_comm]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact mem_thickening_iff.mpr ⟨_,hu,(matrix_close hy hvu).trans he⟩

end WP.V5.MeasuredGeometry.Sampling
