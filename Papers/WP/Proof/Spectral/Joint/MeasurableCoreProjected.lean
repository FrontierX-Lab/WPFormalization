import Papers.WP.Proof.Spectral.Joint.MeasurableCoreRank

/-! Dimension of the span of a countable family projected onto an eigenspace. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Joint.MeasurableCore
open Set PartialSpectral
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem rank_span_iff {ι : Type*} (w : ι → E) (n : ℕ) :
    (∃ v : Fin n → E, LinearIndependent ℂ v ∧ ∀ i, v i ∈ Submodule.span ℂ (range w)) ↔
      ∃ j : Fin n → ι, LinearIndependent ℂ (fun i => w (j i)) := by
  constructor
  · rintro ⟨v, hv, hm⟩
    obtain ⟨b, hb, hspan, hi⟩ := exists_linearIndependent ℂ (range w)
    have h : Nonempty (Fin n ↪ b) := by
      cases finite_or_infinite b with
      | inr h => exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding b)⟩
      | inl h =>
        let := Fintype.ofFinite b
        apply Function.Embedding.nonempty_of_card_le
        apply linearIndependent_le_span_aux' v hv b
        rw [hspan]
        rintro _ ⟨i, rfl⟩
        exact hm i
    obtain ⟨e⟩ := h
    choose j hj using fun i => hb (e i).property
    refine ⟨j, ?_⟩
    simp_rw [hj]
    exact hi.comp e e.injective
  · rintro ⟨j, hj⟩
    exact ⟨_, hj, fun i => Submodule.subset_span (mem_range_self _)⟩

theorem eigenspace_projectable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (x : ℝ) :
    (eigenspace A x).HasOrthogonalProjection := by
  rw [residual_orthogonal A hA x]
  infer_instance

def projectedSpan {ι : Type*} (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : ℝ) (w : ι → E) : Submodule ℂ E :=
  let := eigenspace_projectable A hA x
  Submodule.span ℂ (range fun j => (eigenspace A x).starProjection (w j))

theorem projected_rank_iff (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (s : ℕ → E × E) (hs : closure (range s) = (A.graph : Set (E × E)))
    (x : ℝ) {ι : Type*} (w : ι → E) (n : ℕ) :
    (∃ v : Fin n → E, LinearIndependent ℂ v ∧ ∀ i, v i ∈ projectedSpan A hA x w) ↔
      ∃ j : Fin n → ι, ∃ k : ℕ, ∀ d m : ℕ,
        let c := TopologicalSpace.denseSeq (Fin n → ℂ) d
        ‖c‖ ≤ (k : ℝ) * ‖(∑ i, c i • w (j i)) - ((s m).2 - (x : ℂ) • (s m).1)‖ := by
  unfold projectedSpan
  dsimp only
  rw [rank_span_iff]
  apply exists_congr
  intro j
  convert graph_projected_iff A s hs x (fun i => w (j i)) using 1
  have h {U V : Submodule ℂ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
      (e : U = V) : U.starProjection = V.starProjection := by
    subst V
    rfl
  let := eigenspace_projectable A hA x
  rw [h (residual_orthogonal A hA x)]

omit [CompleteSpace E] in
theorem norm_le_iff_dense (s : ℕ → E) (hs : DenseRange s) (v : E) (b : ℝ) :
    ‖v‖ ≤ b ↔ 0 ≤ b ∧ ∀ j, ‖inner ℂ v (s j)‖ ≤ b * ‖s j‖ := by
  constructor
  · intro h
    exact ⟨(norm_nonneg v).trans h, fun j =>
      (norm_inner_le_norm v (s j)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩
  · rintro ⟨hb, h⟩
    rcases (norm_nonneg v).eq_or_lt with hv | hv
    · exact hv ▸ hb
    have hc : IsClosed {z : E | ‖inner ℂ v z‖ ≤ b * ‖z‖} := isClosed_le (by fun_prop) (by fun_prop)
    have he : ‖inner ℂ v v‖ ≤ b * ‖v‖ := by
      refine closure_minimal ?_ hc (hs v)
      rintro _ ⟨j, rfl⟩
      exact h j
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
      (norm_nonneg _), sq] at he
    exact le_of_mul_le_mul_right he hv

end WP.V5.Task2.CriticalMoving.Joint.MeasurableCore
