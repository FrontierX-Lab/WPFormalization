import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceGeometricCoupling.Marks
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryRawAdapter.Comparison

/-! OWN actual finite-prefix label discrepancy after full-state coalescence.
Every initial and terminal grid value is retained; no moment on T is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.SourceGeometricCoupling
open Common SpineKernel StationaryPath StationaryMaximum StationaryRawAdapter
open WP.Probability.SpineClassicalProposal

lemma trajectoryLabel_succ_exact (x : Trajectory) (k : ℕ) :
    trajectoryLabel x (k+1)=trajectoryLabel x k+stepLabelIncrement (x k) :=
  Finset.sum_range_succ _ _

lemma label_difference_eventually_constant (x y : Trajectory) (T : ℕ)
    (h : ∀ n : ℕ, T ≤ n → x n=y n) (k : ℕ) (hk : T ≤ k) :
    trajectoryLabel x k-trajectoryLabel y k=trajectoryLabel x T-trajectoryLabel y T := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [trajectoryLabel_succ_exact,trajectoryLabel_succ_exact,h n hn]
    linarith

def labelPrefixBound (T : ℕ) (p : Trajectory×Trajectory) : ℝ :=
  maxAbs (T+1) (fun k => trajectoryLabel p.1 k-trajectoryLabel p.2 k)

lemma labelPrefixBound_nonneg (T : ℕ) (p : Trajectory×Trajectory) : 0 ≤ labelPrefixBound T p :=
  maxAbs_nonneg _ _

lemma actual_uniform_label_difference_bound (T : ℕ) (p : Trajectory×Trajectory)
    (h : ∀ n : ℕ, T ≤ n → p.1 n=p.2 n) (k : ℕ) :
    |trajectoryLabel p.1 k-trajectoryLabel p.2 k| ≤ labelPrefixBound T p := by
  rcases le_total k T with hk|hk
  · exact abs_le_maxAbs (T+1) (fun j => trajectoryLabel p.1 j-trajectoryLabel p.2 j) k (by omega)
  · rw [label_difference_eventually_constant p.1 p.2 T h k hk]
    exact abs_le_maxAbs (T+1) (fun j => trajectoryLabel p.1 j-trajectoryLabel p.2 j) T (by omega)

lemma actual_normalized_path_difference_bound (T : ℕ) (p : Trajectory×Trajectory)
    (h : ∀ n : ℕ, T ≤ n → p.1 n=p.2 n) (n : ℕ) (t : Time) :
    |(rawLabelPath n p.1).val t-(rawLabelPath n p.2).val t| ≤
      labelPrefixBound T p/Real.sqrt ((n+1 : ℕ) : ℝ) := by
  rw [rawLabelPath_val,rawLabelPath_val,←sub_div,abs_div,
    abs_of_pos (show (0 : ℝ) < Real.sqrt ((n+1 : ℕ) : ℝ) by positivity)]
  apply (div_le_div_iff_of_pos_right (show (0 : ℝ) < Real.sqrt ((n+1 : ℕ) : ℝ) by positivity)).mpr
  exact actual_uniform_label_difference_bound T p h _

lemma actual_coalescent_j1_bound (T : ℕ) (p : Trajectory×Trajectory)
    (h : ∀ n : ℕ, T ≤ n → p.1 n=p.2 n) (n : ℕ) :
    j1EDist (rawLabelPath n p.1) (rawLabelPath n p.2) ≤
      ENNReal.ofReal (labelPrefixBound T p/Real.sqrt ((n+1 : ℕ) : ℝ)) := by
  apply iInf_le_of_le (OrderIso.refl Time)
  have hc : clockError (OrderIso.refl Time)=0 := by simp [clockError]
  rw [hc]
  apply max_le zero_le
  apply iSup_le
  intro t
  rw [edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (actual_normalized_path_difference_bound T p h n t)

lemma actual_coalescent_j1_tendsto_zero (T : ℕ) (p : Trajectory×Trajectory)
    (h : ∀ n : ℕ, T ≤ n → p.1 n=p.2 n) :
    Tendsto (fun n => j1EDist (rawLabelPath n p.1) (rawLabelPath n p.2)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hs := Real.tendsto_sqrt_atTop.comp hN
  have hr : Tendsto (fun n => labelPrefixBound T p/Real.sqrt ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply] using hs.const_div_atTop (labelPrefixBound T p)
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ => zero_le) (actual_coalescent_j1_bound T p h)
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using he

/-- The geometric coalescence construction supplies all actual marginals
and proves negligible ORIGINAL raw-label path discrepancy, without adding
this current-paper consequence as a field of the generic prior or Source. -/
theorem actual_source_geometric_coupling_and_label_negligibility :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ),
        ∃ Q : Measure (Trajectory×Trajectory), IsProbabilityMeasure Q ∧
          Q.map Prod.fst=S.probability.map Subtype.val ∧ Q.map Prod.snd=stationaryRawLaw ∧
          ∃ T : (Trajectory×Trajectory) → ℕ, Measurable T ∧
            (∀ᵐ p ∂Q, ∀ n : ℕ, T p ≤ n → p.1 n=p.2 n) ∧
            (∀ n : ℕ, Q.real {p | 2*n < T p} ≤ (1-ε)^n) ∧
            (∀ᵐ p ∂Q, Tendsto (fun n => j1EDist (rawLabelPath n p.1) (rawLabelPath n p.2))
              atTop (𝓝 0)) := by
  obtain ⟨ε,hε,hε1,h⟩ := actual_full_source_geometric_coupling
  refine ⟨ε,hε,hε1,?_⟩
  intro θ S
  obtain ⟨Q,hQ,hfst,hsnd,T,hT,hco,hbound⟩ := h θ S
  exact ⟨Q,hQ,hfst,hsnd,T,hT,hco,hbound,
    hco.mono (fun p hp => actual_coalescent_j1_tendsto_zero (T p) p hp)⟩

end WP.V5.Brownian.BC.SourceGeometricCoupling
