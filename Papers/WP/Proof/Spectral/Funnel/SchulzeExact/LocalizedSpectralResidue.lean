import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The local trace of a finite spectral projection recovers its projected
mass. Exhausting the true area recovers the full complex multiplicity. -/

noncomputable section
set_option autoImplicit false

open Filter InnerProductSpace
open scoped BigOperators Topology

namespace WP.V5.Spectral.SchulzeExact

variable {H K I J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Fintype J]

/-- The true chart residue of a finite orthogonal projection is the sum
of its eigenvectors' chart masses. The ambient chart basis cancels by
Parseval. -/
theorem localized_finite_projection_trace (b : HilbertBasis I ℂ K)
    (U : H →L[ℂ] K) (e : J → H) :
    HasSum (fun i => inner ℂ (b i) (U (∑ j, inner ℂ (e j) (U.adjoint (b i)) • e j)))
      (∑ j, ((‖U (e j)‖ ^ 2 : ℝ) : ℂ)) := by
  have h (j : J) : HasSum (fun i => inner ℂ (U (e j)) (b i) * inner ℂ (b i) (U (e j)))
      (inner ℂ (U (e j)) (U (e j))) := b.hasSum_inner_mul_inner (U (e j)) (U (e j))
  have hSum := hasSum_sum (s := Finset.univ) (fun j _ => h j)
  have hValue : (∑ j, inner ℂ (U (e j)) (U (e j))) = (∑ j, ((‖U (e j)‖ ^ 2 : ℝ) : ℂ)) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Complex.ext
    · exact inner_self_eq_norm_sq (𝕜 := ℂ) (U (e j))
    · exact inner_self_im (𝕜 := ℂ) (U (e j))
  rw [← hValue]
  apply hSum.congr
  intro i
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

/-- A finite same-surface localization whose squares preserve the
original energy gives the exact complex rank in the trace residue. -/
theorem localized_finite_projection_trace_partition {A : Type*} [Fintype A]
    (b : HilbertBasis I ℂ K) (U : A → H →L[ℂ] K) (e : J → H) (he : Orthonormal ℂ e)
    (hMass : ∀ x : H, ∑ j, ‖U j x‖ ^ 2 = ‖x‖ ^ 2) :
    (∑ j, ∑' i, inner ℂ (b i)
      (U j (∑ k, inner ℂ (e k) ((U j).adjoint (b i)) • e k))) = (Fintype.card J : ℂ) := by
  have hT (j : A) := (localized_finite_projection_trace b (U j) e).tsum_eq
  simp only [hT]
  rw [Finset.sum_comm]
  have h (k : J) : ∑ j, ((‖U j (e k)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast (hMass (e k)).trans (by rw [he.norm_eq_one k,one_pow])
  exact (Finset.sum_congr rfl (fun k _ => h k)).trans (by simp)

/-- Exhausting the actual eigenfunctions' chart masses recovers their
full multiplicity even when the number of charts varies with the cutoff. -/
theorem localized_spectral_residue_exhaustion {A P : Type*} (l : Filter P)
    (b : HilbertBasis I ℂ K) (charts : P → Finset A) (U : P → A → H →L[ℂ] K)
    (e : J → H) (he : Orthonormal ℂ e)
    (hMass : ∀ x : H, Tendsto (fun p => ∑ j ∈ charts p, ‖U p j x‖ ^ 2) l (𝓝 (‖x‖ ^ 2))) :
    Tendsto (fun p => ∑ j ∈ charts p, ∑' i, inner ℂ (b i)
      (U p j (∑ k, inner ℂ (e k) ((U p j).adjoint (b i)) • e k))) l
      (𝓝 (Fintype.card J : ℂ)) := by
  have h (k : J) : Tendsto (fun p => ∑ j ∈ charts p, ((‖U p j (e k)‖ ^ 2 : ℝ) : ℂ)) l (𝓝 1) := by
    have h' := (Complex.continuous_ofReal.tendsto _).comp (hMass (e k))
    change Tendsto (fun p => ((∑ j ∈ charts p, ‖U p j (e k)‖ ^ 2 : ℝ) : ℂ)) l
      (𝓝 ((‖e k‖ ^ 2 : ℝ) : ℂ)) at h'
    simpa only [Complex.ofReal_sum,he.norm_eq_one k,one_pow,Complex.ofReal_one] using h'
  have hSum := tendsto_finsetSum (s := Finset.univ) (fun k _ => h k)
  have hLimit : (∑ _ : J, (1 : ℂ)) = (Fintype.card J : ℂ) := by simp
  rw [hLimit] at hSum
  have hTrace (p : P) (j : A) := (localized_finite_projection_trace b (U p j) e).tsum_eq
  convert hSum using 1
  funext p
  simp only [hTrace]
  rw [Finset.sum_comm]

end WP.V5.Spectral.SchulzeExact
