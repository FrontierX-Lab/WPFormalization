import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! A bounded compact-chart middle is weakly continuous once all fixed
Fourier basis matrix coefficients are continuous. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter InnerProductSpace
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- Uniformly bounded operators with continuous coefficients on one
actual Hilbert basis have continuous coefficients on all fixed tests. -/
theorem continuous_operator_coefficient_of_basis {X I E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis I ℂ E) (M : X → E →L[ℂ] E) (C : ℝ)
    (hM : ∀ p, ‖M p‖ ≤ C)
    (hEntries : ∀ i j, Continuous (fun p => inner ℂ (b i) (M p (b j)))) (a v : E) :
    Continuous (fun p => inner ℂ a (M p v)) := by
  let S := Submodule.span ℂ (range b)
  have hBasisSpan (i : I) (y : E) (hy : y ∈ S) :
      Continuous (fun p => inner ℂ (b i) (M p y)) := by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact hEntries i j
    | zero => simpa only [map_zero,inner_zero_right] using continuous_const
    | add y z _ _ hy hz =>
      apply (hy.add hz).congr
      intro p
      change inner ℂ (b i) (M p y) + inner ℂ (b i) (M p z) = inner ℂ (b i) (M p (y + z))
      rw [map_add,inner_add_right]
    | smul c y _ hy =>
      apply ((continuous_const (y := c)).mul hy).congr
      intro p
      change c * inner ℂ (b i) (M p y) = inner ℂ (b i) (M p (c • y))
      rw [map_smul,inner_smul_right]
  have hSpan (x y : E) (hx : x ∈ S) (hy : y ∈ S) :
      Continuous (fun p => inner ℂ x (M p y)) := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hBasisSpan i y hy
    | zero => simpa only [inner_zero_left] using continuous_const
    | add x z _ _ hx hz =>
      apply (hx.add hz).congr
      intro p
      change inner ℂ x (M p y) + inner ℂ z (M p y) = inner ℂ (x + z) (M p y)
      rw [inner_add_left]
    | smul c x _ hx =>
      apply ((continuous_const (y := (starRingEnd ℂ) c)).mul hx).congr
      intro p
      change (starRingEnd ℂ) c * inner ℂ x (M p y) = inner ℂ (c • x) (M p y)
      rw [inner_smul_left]
  have hDense (x : E) : x ∈ closure (S : Set E) := by
    change x ∈ S.topologicalClosure
    rw [b.dense_span]
    trivial
  obtain ⟨aₙ,haS,ha⟩ := mem_closure_iff_seq_limit.mp (hDense a)
  obtain ⟨vₙ,hvS,hv⟩ := mem_closure_iff_seq_limit.mp (hDense v)
  let F (n : ℕ) (p : X) := inner ℂ (aₙ n) (M p (vₙ n))
  let G (p : X) := inner ℂ a (M p v)
  let B (n : ℕ) := (‖aₙ n-a‖ * (C * ‖vₙ n‖)) + ‖a‖ * (C * ‖vₙ n-v‖)
  have ha₀ : Tendsto (fun n => ‖aₙ n-a‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (ha.sub (tendsto_const_nhds (x := a))).norm
  have hv₀ : Tendsto (fun n => ‖vₙ n-v‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hv.sub (tendsto_const_nhds (x := v))).norm
  have hT : Tendsto B atTop (𝓝 0) := by
    simpa only [B,zero_mul,mul_zero,add_zero] using
      (ha₀.mul (hv.norm.const_mul C)).add ((hv₀.const_mul C).const_mul ‖a‖)
  have hBound (n : ℕ) (p : X) : dist (F n p) (G p) ≤ B n := by
    rw [dist_eq_norm]
    have he : F n p - G p = inner ℂ (aₙ n-a) (M p (vₙ n)) +
        inner ℂ a (M p (vₙ n-v)) := by
      simp only [F,G,inner_sub_left,inner_sub_right,map_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · apply (norm_inner_le_norm _ _).trans
      exact mul_le_mul_of_nonneg_left
        (((M p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)))
        (norm_nonneg _)
    · apply (norm_inner_le_norm _ _).trans
      exact mul_le_mul_of_nonneg_left
        (((M p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)))
        (norm_nonneg _)
  have hUniform : TendstoUniformly F G atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hT.eventually (gt_mem_nhds hε)] with n hn p
    rw [dist_comm]
    exact (hBound n p).trans_lt hn
  exact hUniform.continuous (Eventually.of_forall (fun n => hSpan _ _ (haS n) (hvS n))).frequently

end WP.V5.Spectral.SchulzeExact
