module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set LinearPMap
open scoped ComplexConjugate Topology

namespace WP.V5.Spectral.OperatorFormCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def positiveShift (A : E →ₗ.[ℂ] E) (t : ℝ) : A.domain →ₗ[ℂ] E :=
  A.toFun + (t : ℂ) • A.domain.subtype

omit [CompleteSpace E] in
private theorem positiveShift_apply (A : E →ₗ.[ℂ] E) (t : ℝ) (v : A.domain) :
    positiveShift A t v = A v + (t : ℂ) • (v : E) := rfl

/-- For a nonnegative self-adjoint operator the range of every positive
shift is dense. An orthogonal vector belongs to the actual adjoint domain
and would be a negative eigenvector. -/
private theorem positiveShift_dense (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hPos : ∀ v : A.domain, 0 ≤ (inner ℂ (v : E) (A v)).re) (t : ℝ) (ht : 0 < t) :
    DenseRange (positiveShift A t) := by
  let S := (positiveShift A t).range
  have hOrth : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hPair (v : A.domain) : inner ℂ y (A v + (t : ℂ) • (v : E)) = 0 := by
      exact (S.mem_orthogonal' y).mp hy (positiveShift A t v) (LinearMap.mem_range_self _ _)
    have hFormal (v : A.domain) : inner ℂ ((-(t : ℂ)) • y) (v : E) = inner ℂ y (A v) := by
      have hp := hPair v
      rw [inner_add_right, inner_smul_right] at hp
      rw [inner_smul_left, _root_.map_neg, Complex.conj_ofReal, neg_mul]
      exact (eq_neg_of_add_eq_zero_left hp).symm
    have hyDom := A.mem_adjoint_domain_of_exists y ⟨_, hFormal⟩
    let w : A†.domain := ⟨y, hyDom⟩
    have hw : A† w = (-(t : ℂ)) • y := A.adjoint_apply_eq hA.dense_domain w hFormal
    have heq : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
    have hG : (y, (-(t : ℂ)) • y) ∈ A.graph := by
      rw [← heq, ← hw]
      exact A†.mem_graph w
    obtain ⟨v, hv, hAv⟩ := A.mem_graph_iff.mp hG
    have hq := hPos v
    change (v : E) = y at hv
    change A v = (-(t : ℂ)) • y at hAv
    rw [hAv, hv, inner_smul_right, neg_mul, Complex.neg_re, Complex.re_ofReal_mul] at hq
    rw [show (inner ℂ y y).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) y] at hq
    have hNonneg : 0 ≤ -(t * ‖y‖ ^ 2) := hq
    have hNorm : ‖y‖ = 0 := by
      have hZero : t * ‖y‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
      simpa [ht.ne'] using hZero
    rw [norm_eq_zero.mp hNorm]
    exact (⊥ : Submodule ℂ E).zero_mem
  have hCl : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hOrth, Submodule.bot_orthogonal_eq_top]
  intro y
  change y ∈ S.topologicalClosure
  rw [hCl]
  exact Submodule.mem_top

/-- The same positive shift has dense range when evaluated on the given
subspace of the original operator graph with full graph closure. -/
theorem shifted_graph_core_dense (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hPos : ∀ v : A.domain, 0 ≤ (inner ℂ (v : E) (A v)).re)
    (D : Submodule ℂ (E × E)) (hD : D.topologicalClosure = A.graph)
    (t : ℝ) (ht : 0 < t) : DenseRange (fun p : D ↦ p.val.2 + (t : ℂ) • p.val.1) := by
  let B (p : E × E) : E := p.2 + (t : ℂ) • p.1
  have hB : Continuous B := by
    unfold B
    exact continuous_snd.add (continuous_const.smul continuous_fst)
  have hImage : B '' (D : Set (E × E)) = range (fun p : D ↦ p.val.2 + (t : ℂ) • p.val.1) := by
    ext a
    exact ⟨fun ⟨p, hp, ha⟩ ↦ ⟨⟨p, hp⟩, ha⟩, fun ⟨p, ha⟩ ↦ ⟨p.val, p.prop, ha⟩⟩
  intro y
  rw [← hImage]
  apply closure_minimal _ isClosed_closure (positiveShift_dense A hA hPos t ht y)
  rintro _ ⟨v, rfl⟩
  have hv : ((v : E), A v) ∈ closure (D : Set (E × E)) := by
    change ((v : E), A v) ∈ D.topologicalClosure
    rw [hD]
    exact A.mem_graph v
  exact image_closure_subset_closure_image hB (mem_image_of_mem B hv)

end WP.V5.Spectral.OperatorFormCore
