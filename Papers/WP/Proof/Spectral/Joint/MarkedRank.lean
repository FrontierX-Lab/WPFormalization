import Papers.WP.Proof.Spectral.Joint.SpectralFamily

/-! A Borel rank test for kernels of continuously varying operators.
A dense sequence of finite tuples tests linear independence of their projections
onto the kernel. Distances from the adjoint range give closed tests. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory PartialSpectral
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem projected_independent_iff (T : E →L[ℂ] E) {n : ℕ} (v : Fin n → E) :
    LinearIndependent ℂ (fun i => T.ker.starProjection (v i)) ↔
      ∃ k : ℕ, ∀ c : Fin n → ℂ, ∀ w : E,
        ‖c‖ ≤ (k : ℝ) * ‖(∑ i, c i • v i) - ContinuousLinearMap.adjoint T w‖ := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff'] at h
    obtain ⟨K, _, hK⟩ := LinearMap.exists_antilipschitzWith _ h
    obtain ⟨k, hk⟩ := exists_nat_ge (K : ℝ)
    refine ⟨k, fun c w => ?_⟩
    have hb := hK.le_mul_dist c 0
    simp only [map_zero, dist_zero_right, LinearMap.lsum_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smulRight_apply,
      LinearMap.id_apply] at hb
    have hm : ContinuousLinearMap.adjoint T w ∈ T.kerᗮ := by
      rw [T.orthogonal_ker]
      exact Submodule.le_topologicalClosure _ ⟨w, rfl⟩
    have hp := T.ker.norm_starProjection_apply_le
      ((∑ i, c i • v i) - ContinuousLinearMap.adjoint T w)
    rw [map_sub, (T.ker.starProjection_apply_eq_zero_iff).mpr hm, sub_zero, map_sum] at hp
    simp only [map_smul] at hp
    exact hb.trans (mul_le_mul hk hp (norm_nonneg _) (Nat.cast_nonneg _))
  · rintro ⟨k, hk⟩
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let x := ∑ j, c j • v j
    have hmem : x ∈ T.kerᗮ := by
      apply (T.ker.starProjection_apply_eq_zero_iff).mp
      simpa only [x, map_sum, map_smul] using hc
    rw [T.orthogonal_ker] at hmem
    have hclosed : IsClosed {z : E | ‖c‖ ≤ (k : ℝ) * ‖x - z‖} :=
      isClosed_le continuous_const (by fun_prop)
    have he : ‖c‖ ≤ (k : ℝ) * ‖x - x‖ := by
      apply closure_minimal (s := (ContinuousLinearMap.adjoint T).range) _ hclosed hmem
      rintro _ ⟨w, rfl⟩
      exact hk c w
    simp only [sub_self, norm_zero, mul_zero] at he
    exact congrFun (norm_eq_zero.mp (le_antisymm he (norm_nonneg _))) i

private theorem measurable_kernel_test {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace E]
    {T : X → E →L[ℂ] E} (hT : Continuous T) (n : ℕ) :
    MeasurableSet {x | ∃ v : Fin n → E, LinearIndependent ℂ v ∧ ∀ i, v i ∈ (T x).ker} := by
  let f := TopologicalSpace.denseSeq (Fin n → E)
  have hset : {x | ∃ v : Fin n → E, LinearIndependent ℂ v ∧ ∀ i, v i ∈ (T x).ker} =
      ⋃ j : ℕ, {x | LinearIndependent ℂ (fun i => (T x).ker.starProjection (f j i))} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨v, hv, hm⟩
      let P := fun w : Fin n → E => fun i => (T x).ker.starProjection (w i)
      have ho : IsOpen {w : Fin n → E | LinearIndependent ℂ (P w)} :=
        isOpen_setOfPred_linearIndependent.preimage (show Continuous P by unfold P; fun_prop)
      have hp : P v = v := funext fun i => Submodule.starProjection_eq_self_iff.mpr (hm i)
      have hd : Dense (range f) := TopologicalSpace.denseRange_denseSeq _
      obtain ⟨w, ⟨j, rfl⟩, hw⟩ := hd.exists_mem_open ho
        ⟨v, show LinearIndependent ℂ (P v) from hp.symm ▸ hv⟩
      exact ⟨j, hw⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, hj, fun i => Submodule.starProjection_apply_mem _ _⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro j
  simp_rw [projected_independent_iff, ofPred_exists, ofPred_forall]
  apply MeasurableSet.iUnion
  intro k
  apply IsClosed.measurableSet
  exact isClosed_iInter fun c => isClosed_iInter fun w =>
    isClosed_le continuous_const (by fun_prop)

theorem measurable_extendedDimension_ker {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace E]
    {T : X → E →L[ℂ] E} (hT : Continuous T) :
    Measurable (fun x => extendedDimension (T x).ker) := by
  unfold extendedDimension
  apply Measurable.iSup
  intro n
  let s := {x | ∃ v : Fin n → E, LinearIndependent ℂ v ∧ ∀ i, v i ∈ (T x).ker}
  convert (show Measurable (fun _ : X => (n : ℝ≥0∞)) from measurable_const).indicator
    (measurable_kernel_test hT n) using 1
  funext x
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]
    exact iSup_pos h
  · rw [Set.indicator_of_notMem h]
    exact iSup_neg h

end WP.V5.Task2.CriticalMoving.Joint
