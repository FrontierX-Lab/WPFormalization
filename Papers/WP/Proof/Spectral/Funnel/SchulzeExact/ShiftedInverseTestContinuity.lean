import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ShiftedInverseTestDensity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Continuous tested negative resolvents yield joint continuity for all
continuous multipliers on the common shifted inverse spectrum. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology NNReal

namespace WP.V5.Spectral.SchulzeExact

/-- A uniformly bounded family of scalar calculus evaluations is determined
continuously by testing its negative resolvents and the constant function. -/
theorem continuous_shiftedInverseTest_matrix
    {T : Type*} [TopologicalSpace T]
    (L : T → C(InverseSpectrumInterval, ℝ) →L[ℝ] ℂ)
    (M : ℝ) (hM : ∀ t, ‖L t‖ ≤ M)
    (hOne : Continuous fun t => L t 1)
    (hShift : ∀ a, Continuous fun t => L t (shiftedInverseTest a)) :
    Continuous (fun p : T × C(InverseSpectrumInterval, ℝ) => L p.1 p.2) := by
  let E := C(InverseSpectrumInterval, ℝ)
  let S := insert (1 : E) (range shiftedInverseTest)
  let good : Set E := {f | Continuous fun t => L t f}
  have hSpan : (Submodule.span ℝ S : Set E) ⊆ good := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases mem_insert_iff.mp hg with (rfl | ⟨a,rfl⟩)
      · exact hOne
      · exact hShift a
    | zero =>
      change Continuous fun t => L t 0
      simpa only [map_zero] using (continuous_const : Continuous (fun _ : T => (0 : ℂ)))
    | add f g _ _ hf hg =>
      change Continuous fun t => L t (f + g)
      have hc : Continuous (fun t => L t f + L t g) := hf.add hg
      simpa only [map_add] using hc
    | smul a f _ hf =>
      change Continuous fun t => L t (a • f)
      have hc : Continuous (fun t => a • L t f) := (continuous_const (y := a)).smul hf
      simpa only [map_smul] using hc
  have hDiff (t : T) (f g : E) : dist (L t f) (L t g) ≤ max M 1 * dist f g := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (L t).le_opNorm (f - g) |>.trans
      (mul_le_mul_of_nonneg_right ((hM t).trans (le_max_left _ _)) (norm_nonneg _))
  have hClosed : IsClosed good := by
    apply isClosed_of_closure_subset
    intro f hf
    obtain ⟨u, hu, htu⟩ := mem_closure_iff_seq_limit.mp hf
    change Continuous fun t => L t f
    have hU : TendstoUniformly (fun n t => L t (u n)) (fun t => L t f) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hPos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
      filter_upwards [Metric.tendsto_nhds.mp htu (ε / max M 1) (div_pos hε hPos)] with n hdist t
      refine (hDiff t f (u n)).trans_lt ?_
      rw [dist_comm f]
      simpa only [mul_comm] using (lt_div_iff₀ hPos).1 hdist
    exact hU.continuous (Frequently.of_forall hu)
  have hEvery f : Continuous fun t => L t f :=
    closure_minimal hSpan hClosed (shiftedInverseTest_span_dense.symm ▸ mem_univ f)
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (fun q : T × E => L q.1 q.2) (𝓝 p) (𝓝 (L p.1 p.2))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hPos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hFst : ∀ᶠ q : T × E in 𝓝 p, dist (L q.1 p.2) (L p.1 p.2) < ε / 2 :=
    Metric.tendsto_nhds.mp ((hEvery p.2).comp continuous_fst).continuousAt _ (by positivity)
  have hSnd : ∀ᶠ q : T × E in 𝓝 p, dist q.2 p.2 < ε / (2 * max M 1) :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt _ (by positivity)
  filter_upwards [hFst,hSnd] with q hq₁ hq₂
  calc
    dist (L q.1 q.2) (L p.1 p.2) ≤
        dist (L q.1 q.2) (L q.1 p.2) + dist (L q.1 p.2) (L p.1 p.2) := dist_triangle _ _ _
    _ ≤ max M 1 * dist q.2 p.2 + dist (L q.1 p.2) (L p.1 p.2) :=
      add_le_add (hDiff q.1 q.2 p.2) le_rfl
    _ < ε := by
      have hq₂' := (lt_div_iff₀ (show 0 < 2 * max M 1 from by positivity)).1 hq₂
      nlinarith only [hq₁, hq₂']

end WP.V5.Spectral.SchulzeExact
