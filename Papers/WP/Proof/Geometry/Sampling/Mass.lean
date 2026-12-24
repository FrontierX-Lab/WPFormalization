import Papers.WP.Proof.Geometry.Sampling.Cutoffs

/-! Finite supported centers and probability bounds for the continuous cutoffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

theorem centers (X : PolishPointedProbability) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (p : Fin k → X) (K : Set X), (∀ i, p i ∈ X.measure.support) ∧
      MeasurableSet K ∧ X.measure.real Kᶜ ≤ r ∧
      ∀ x ∈ K, ∃ i, dist (p i) x < r := by
  obtain ⟨K,hs,hK,hμ⟩ := (Measure.isClosed_support (μ := X.measure)).measurableSet
    |>.exists_isCompact_sdiff_lt (measure_ne_top X.measure _) (ENNReal.ofReal_pos.mpr hr).ne'
  obtain ⟨t, ht, hf, he⟩ := hK.finite_cover_balls hr
  let _ := hf.fintype
  let e := Fintype.equivFin t
  refine ⟨_, fun i => (e.symm i).val, K, fun i => hs (ht (e.symm i).property),
    hK.measurableSet, ?_, ?_⟩
  · have hle : X.measure Kᶜ ≤ X.measure (X.measure.support \ K) := by
      have h : Kᶜ ⊆ (X.measure.support \ K) ∪ X.measure.supportᶜ := by tauto_set
      exact (measure_mono h).trans ((measure_union_le _ _).trans
        (by rw [Measure.measure_compl_support, add_zero]))
    exact ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top X.measure _)).mp
      (hle.trans_lt hμ)).le
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (he hx)
  refine ⟨e ⟨z,hz⟩, ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply, dist_comm]
  exact hxz

variable {k : ℕ} (X : PolishPointedProbability) (p : Fin k → X)
    {r : ℝ} (hr : 0 < r) (s : Finset (Fin k))

theorem integrable_cutoff (r : ℝ) :
    Integrable (fun x => covered r s (fun i => dist (p i) x)) X.measure := by
  have hc : Continuous (fun x => covered r s (fun i => dist (p i) x)) := by
    unfold covered ramp
    fun_prop
  refine Integrable.mono' (integrable_const (1 : ℝ)) hc.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (covered_bounds _ _ _).1]
  exact (covered_bounds _ _ _).2

include hr in
theorem measure_le_mass {U : Set X} (hU : MeasurableSet U)
    (hu : ∀ x ∈ U, ∃ i ∈ s, dist (p i) x < r) :
    X.measure.real U ≤ mass X p r s := by
  rw [← integral_indicator_one hU]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hU)
    (integrable_cutoff X p s r) ?_
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨i, hi, hd⟩ := hu x hx
    rw [indicator_of_mem hx]
    exact (covered_one (x := fun j => dist (p j) x) hr i hi hd).ge
  · rw [indicator_of_notMem hx]
    exact (covered_bounds _ _ _).1

include hr in
theorem mass_le_measure {U : Set X} (hU : MeasurableSet U)
    (hu : ∀ x, ∀ i ∈ s, dist (p i) x < 2 * r → x ∈ U) :
    mass X p r s ≤ X.measure.real U := by
  rw [← integral_indicator_one hU]
  refine integral_mono (integrable_cutoff X p s r)
    ((integrable_const (1 : ℝ)).indicator hU) ?_
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    exact (covered_bounds _ _ _).2
  · rw [indicator_of_notMem hx]
    exact (covered_zero hr (fun i hi => le_of_not_gt fun h => hx (hu x i hi h))).le

end WP.V5.MeasuredGeometry.Sampling
