import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

/-! A rank test on the graph of a self-adjoint operator using only a countable
family of vectors. No choice of a common Hilbert space is needed. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint.MeasurableCore

open Set PartialSpectral WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem residual_orthogonal (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : ℝ) :
    eigenspace A x =
      (A.graph.map (LinearMap.snd ℂ E E - (x : ℂ) • LinearMap.fst ℂ E E))ᗮ := by
  let S := A.graph.map (LinearMap.snd ℂ E E - (x : ℂ) • LinearMap.fst ℂ E E)
  ext y
  have he : y ∈ eigenspace A x ↔ (y, (x : ℂ) • y) ∈ A.graph := by
    rw [mem_eigenspace_iff, A.mem_graph_iff]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨⟨y, hy⟩, rfl, h⟩
    · rintro ⟨u, rfl, hu⟩
      exact ⟨u.property, hu⟩
  have hh : A.graph = A.graph.adjoint := by
    rw [← A.adjoint_graph_eq_graph_adjoint hA.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hA]
  rw [he]
  change (y, (x : ℂ) • y) ∈ A.graph ↔ y ∈ Sᗮ
  rw [hh, Submodule.mem_adjoint_iff, S.mem_orthogonal]
  constructor
  · intro h z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hz
    change inner ℂ (b - (x : ℂ) • a) y = 0
    simpa only [inner_sub_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      using h a b hab
  · intro h a b hab
    have hz := h (b - (x : ℂ) • a) ⟨(a, b), hab, rfl⟩
    change inner ℂ b y - inner ℂ a ((x : ℂ) • y) = 0
    simpa only [inner_sub_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal] using hz

private theorem projected_test (S : Submodule ℂ E) {n : ℕ} (v : Fin n → E) :
    LinearIndependent ℂ (fun i => Sᗮ.starProjection (v i)) ↔
      ∃ k : ℕ, ∀ c : Fin n → ℂ, ∀ w ∈ S,
        ‖c‖ ≤ (k : ℝ) * ‖(∑ i, c i • v i) - w‖ := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff'] at h
    obtain ⟨K, _, hK⟩ := LinearMap.exists_antilipschitzWith _ h
    obtain ⟨k, hk⟩ := exists_nat_ge (K : ℝ)
    refine ⟨k, fun c w hw => ?_⟩
    have hb := hK.le_mul_dist c 0
    simp only [map_zero, dist_zero_right, LinearMap.lsum_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smulRight_apply,
      LinearMap.id_apply] at hb
    have hm : w ∈ Sᗮᗮ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      exact Submodule.le_topologicalClosure _ hw
    have hp := Sᗮ.norm_starProjection_apply_le ((∑ i, c i • v i) - w)
    rw [map_sub, Sᗮ.starProjection_apply_eq_zero_iff.mpr hm, sub_zero, map_sum] at hp
    simp only [map_smul] at hp
    exact hb.trans (mul_le_mul hk hp (norm_nonneg _) (Nat.cast_nonneg _))
  · rintro ⟨k, hk⟩
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let x := ∑ j, c j • v j
    have hmem : x ∈ Sᗮᗮ := by
      apply Sᗮ.starProjection_apply_eq_zero_iff.mp
      simpa only [x, map_sum, map_smul] using hc
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hmem
    have hclosed : IsClosed {z : E | ‖c‖ ≤ (k : ℝ) * ‖x - z‖} :=
      isClosed_le continuous_const (by fun_prop)
    have he : ‖c‖ ≤ (k : ℝ) * ‖x - x‖ :=
      closure_minimal (s := (S : Set E)) (fun w hw => hk c w hw) hclosed hmem
    simp only [sub_self, norm_zero, mul_zero] at he
    exact congrFun (norm_eq_zero.mp (le_antisymm he (norm_nonneg _))) i

theorem graph_input_dense (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (s : ℕ → E × E) (hs : closure (range s) = (A.graph : Set (E × E)))
    : DenseRange (fun m => (s m).1) := by
  intro y
  apply closure_minimal (s := (A.domain : Set E)) _ isClosed_closure (hA.dense_domain y)
  intro u hu
  have hh : (u, A ⟨u, hu⟩) ∈ closure (range s) := by
    rw [hs]
    exact A.mem_graph ⟨u, hu⟩
  refine (closure_minimal (s := range s) (t := Prod.fst ⁻¹'
    closure (range (fun m => (s m).1))) ?_ (isClosed_closure.preimage continuous_fst) hh)
  rintro _ ⟨m, rfl⟩
  exact subset_closure (mem_range_self m)

theorem graph_projected_iff (A : E →ₗ.[ℂ] E)
    (s : ℕ → E × E) (hs : closure (range s) = (A.graph : Set (E × E)))
    (x : ℝ) {n : ℕ} (v : Fin n → E) :
    let S := A.graph.map (LinearMap.snd ℂ E E - (x : ℂ) • LinearMap.fst ℂ E E)
    LinearIndependent ℂ (fun i => Sᗮ.starProjection (v i)) ↔
      ∃ k : ℕ, ∀ d m : ℕ,
        let c := TopologicalSpace.denseSeq (Fin n → ℂ) d
        ‖c‖ ≤ (k : ℝ) * ‖(∑ i, c i • v i) - ((s m).2 - (x : ℂ) • (s m).1)‖ := by
  let S := A.graph.map (LinearMap.snd ℂ E E - (x : ℂ) • LinearMap.fst ℂ E E)
  dsimp only
  rw [projected_test]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun d m => hk _ _ ⟨s m, ?_, rfl⟩⟩
    change s m ∈ (A.graph : Set (E × E))
    rw [← hs]
    exact subset_closure (mem_range_self m)
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    intro c w hw
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hw
    let U (p : E × E) (e : Fin n → ℂ) :=
      ‖e‖ ≤ (k : ℝ) * ‖(∑ i, e i • v i) - (p.2 - (x : ℂ) • p.1)‖
    have HC : IsClosed {p : E × E | U p c} := isClosed_le continuous_const (by fun_prop)
    have hh : (a, b) ∈ closure (range s) := by rw [hs]; exact hab
    refine closure_minimal (s := range s) ?_ HC hh
    rintro _ ⟨m, rfl⟩
    have hd : Dense (range (TopologicalSpace.denseSeq (Fin n → ℂ))) :=
      TopologicalSpace.denseRange_denseSeq _
    have He : IsClosed {e | U (s m) e} := isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ He (hd c)
    rintro _ ⟨d, rfl⟩
    exact hk d m

/-- Countable characterization of the existence of n independent eigenvectors.
The countable tests also cover the zero eigenspace and embedded eigenvalues. -/
theorem graph_rank_iff (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (s : ℕ → E × E) (hs : closure (range s) = (A.graph : Set (E × E)))
    (x : ℝ) (n : ℕ) :
    (∃ v : Fin n → E, LinearIndependent ℂ v ∧ ∀ i, v i ∈ eigenspace A x) ↔
      ∃ j : Fin n → ℕ, ∃ k : ℕ, ∀ d m : ℕ,
        let c := TopologicalSpace.denseSeq (Fin n → ℂ) d
        ‖c‖ ≤ (k : ℝ) * ‖(∑ i, c i • (s (j i)).1) - ((s m).2 - (x : ℂ) • (s m).1)‖ := by
  let S := A.graph.map (LinearMap.snd ℂ E E - (x : ℂ) • LinearMap.fst ℂ E E)
  rw [residual_orthogonal A hA x]
  constructor
  · rintro ⟨v, hv, hm⟩
    have hdf := graph_input_dense A hA s hs
    have hd : Dense (range (fun j : Fin n → ℕ => fun i => (s (j i)).1)) :=
      DenseRange.piMap (fun _ : Fin n => hdf)
    let P := fun w : Fin n → E => fun i => Sᗮ.starProjection (w i)
    have ho : IsOpen {w : Fin n → E | LinearIndependent ℂ (P w)} :=
      isOpen_setOfPred_linearIndependent.preimage (show Continuous P by unfold P; fun_prop)
    have hp : P v = v := funext fun i => Submodule.starProjection_eq_self_iff.mpr (hm i)
    obtain ⟨w, ⟨j, rfl⟩, hw⟩ := hd.exists_mem_open ho
      ⟨v, show LinearIndependent ℂ (P v) from hp.symm ▸ hv⟩
    exact ⟨j, (graph_projected_iff A s hs x (fun i => (s (j i)).1)).mp hw⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, (graph_projected_iff A s hs x (fun i => (s (j i)).1)).mpr hj,
      fun i => Submodule.starProjection_apply_mem _ _⟩

end WP.V5.Task2.CriticalMoving.Joint.MeasurableCore
