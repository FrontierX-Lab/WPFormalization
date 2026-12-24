import Papers.WP.Proof.Geometry.Sampling.Mass
import Papers.WP.Proof.Geometry.Sampling.Glue

/-! From simultaneous mass inequalities to the original GP cost. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

variable {k : ℕ} {r : ℝ} {X Y : PolishPointedProbability}
  {p : Fin k → X} {q : Fin k → Y} {K : Set X}

theorem control_mass (hr : 0 < r) (hK : MeasurableSet K) (ht : X.measure.real Kᶜ ≤ r)
    (hoc : ∀ x ∈ K, ∃ i, dist (p i) x < r)
    (hm : ∀ s, mass X p r s ≤ mass Y q r s + r)
    {U : Set X} {V : Set Y} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (h : ∀ i x y, x ∈ U → dist (p i) x < r → dist (q i) y < 2 * r → y ∈ V) :
    X.measure.real U ≤ Y.measure.real V + 2 * r := by
  classical
  let s := Finset.univ.filter (fun i => ∃ x ∈ U, dist (p i) x < r)
  have h₁ : X.measure.real (U ∩ K) ≤ mass X p r s := by
    apply measure_le_mass X p hr s (hu.inter hK)
    rintro x ⟨hx,hx'⟩
    obtain ⟨i,hi⟩ := hoc x hx'
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hi⟩, hi⟩
  have h₂ : mass Y q r s ≤ Y.measure.real V := by
    apply mass_le_measure Y q hr s hv
    intro y i hi hy
    obtain ⟨x,hx,hx'⟩ := (Finset.mem_filter.mp hi).2
    exact h i x y hx hx' hy
  have h₃ := (measureReal_mono (μ := X.measure) (show U ⊆ (U ∩ K) ∪ Kᶜ by tauto_set)).trans
    (measureReal_union_le _ _)
  linarith only [h₁,h₂,h₃,hm s,ht]

theorem control_distance {V : Type} [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (hr : 0 < r) (hK : MeasurableSet K) (ht : X.measure.real Kᶜ ≤ r)
    (hoc : ∀ x ∈ K, ∃ i, dist (p i) x < r)
    (hm : ∀ s, mass X p r s ≤ mass Y q r s + r)
    {f : X → V} {g : Y → V} (hf : Isometry f) (hg : Isometry g)
    (ha : ∀ i, dist (f (p i)) (g (q i)) = r) :
    levyProkhorovDist (X.measure.map f) (Y.measure.map g) ≤ 4 * r := by
  have hf' := hf.continuous.measurable
  have hg' := hg.continuous.measurable
  apply levyProkhorovDist_le_of_forall_le _ _ (by positivity)
  intro ε B he hB
  rw [Measure.map_apply hf' hB, Measure.map_apply hg' isOpen_thickening.measurableSet]
  apply (ENNReal.toReal_le_toReal (measure_ne_top X.measure _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top Y.measure _, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (measure_ne_top Y.measure _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]
  refine le_trans (control_mass hr hK ht hoc hm (hf' hB)
    (hg' isOpen_thickening.measurableSet) ?_) (add_le_add le_rfl (by linarith))
  intro i x y hx hx' hy
  refine mem_thickening_iff.mpr ⟨f x, hx, ?_⟩
  rw [dist_comm]
  have h₁ := dist_triangle (f x) (f (p i)) (g y)
  have h₂ := dist_triangle (f (p i)) (g (q i)) (g y)
  rw [hf.dist_eq, dist_comm x] at h₁
  rw [hg.dist_eq, ha] at h₂
  linarith only [hx', hy, h₁, h₂, he]

end WP.V5.MeasuredGeometry.Sampling
