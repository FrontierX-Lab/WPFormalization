import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeCoordinates

/-! The real inverse function theorem with locally uniform inverse derivative bounds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Filter
open scoped _root_.Topology

variable {d : ℕ} {x : Model d} {I : Type} {U : Set (Model d)}

theorem controlled_chart {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E}
    (h : ContDiffAt ℝ 1 f p) {A : E ≃L[ℝ] F} (hd : HasFDerivAt f A.toContinuousLinearMap p) :
    ∃ (S : Set E) (L : E → E ≃L[ℝ] F) (B : ℝ), IsOpen S ∧ p ∈ S ∧ Set.InjOn f S ∧
      0 ≤ B ∧ ∀ y ∈ S, HasFDerivAt f (L y).toContinuousLinearMap y ∧
        ‖(L y).symm.toContinuousLinearMap‖ ≤ B := by
  classical
  have hs := h.hasStrictFDerivAt one_ne_zero
  rw [hd.fderiv] at hs
  let u := hs.toOpenPartialHomeomorph f
  have ht := h.continuousAt_fderiv one_ne_zero
  have hi : (fderiv ℝ f p).IsInvertible := ⟨A,hd.fderiv.symm⟩
  let g := fun x => ‖(fderiv ℝ f x).inverse‖
  have hc : ContinuousAt g p :=
    (hi.contDiffAt_map_inverse (n := 1)).continuousAt.comp ht |>.norm
  have hn : ∀ᶠ y in 𝓝 p, y ∈ u.source ∧ ∃ L : E ≃L[ℝ] F,
      HasFDerivAt f L.toContinuousLinearMap y ∧ ‖L.symm.toContinuousLinearMap‖ ≤ g p + 1 := by
    filter_upwards [u.open_source.eventually_mem hs.mem_toOpenPartialHomeomorph_source,
      ht.eventually hi.eventually_nhds,h.eventually (by simp),
      hc.eventually (gt_mem_nhds (lt_add_one (g p)))] with y hy hiy hdy hby
    obtain ⟨L,hL⟩ := hiy
    refine ⟨hy,L,?_,?_⟩
    · rw [hL]
      exact (hdy.differentiableAt one_ne_zero).hasFDerivAt
    · rw [← ContinuousLinearMap.inverse_equiv,hL]
      exact le_of_lt hby
  obtain ⟨S,hS,ho,hp⟩ := mem_nhds_iff.mp hn
  let _ : Nonempty (E ≃L[ℝ] F) := ⟨A⟩
  choose! L hL using fun y (hy : y ∈ S) => (hS hy).2
  exact ⟨S,L,g p + 1,ho,hp,u.injOn.mono (fun _ hy => (hS hy).1),
    by unfold g; positivity,hL⟩


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
