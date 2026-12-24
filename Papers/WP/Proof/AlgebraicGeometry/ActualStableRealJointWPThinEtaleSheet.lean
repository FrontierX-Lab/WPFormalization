import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEtalePoint

/-! Actual étale complex points have continuous local sections preserving analytic disk germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

variable {R T : Scheme.{0}} {I : Type} {L : Filter I}

theorem affine_branch [IsAffine R] [IsAffine T] (p : T ⟶ R) [Etale p] (t : Point T) :
    ∃ B : Point R → Point T, B (t ≫ p) = t ∧
      (∀ᶠ y in around (t ≫ p), B y ≫ p = y ∧ PointLimit B (around y) (B y) ∧
        ∀ (a : ℂ → Point R) (z : ℂ), a z = y → AnalyticPoints a z → AnalyticPoints (B ∘ a) z) ∧
      ∀ᶠ w in around t, B (w ≫ p) = w := by
  let _ : Algebra Γ(R, ⊤) Γ(T, ⊤) := p.appTop.hom.toAlgebra
  let _ : Algebra.Etale Γ(R, ⊤) Γ(T, ⊤) :=
    HasRingHomProperty.appTop (P := @Etale) p inferInstance
  obtain ⟨v,hv,hg,he⟩ := etale_section (R := Γ(R, ⊤)) (complexPointEval t)
  let B := fun y : Point R => ofEval (v (complexPointEval y))
  have h : ∀ᶠ y in around (t ≫ p), B y ≫ p = y ∧ PointLimit B (around y) (B y) := by
    have hc : Tendsto complexPointEval (around (t ≫ p))
        (𝓝 ((complexPointEval t).comp p.appTop.hom)) := by
      rw [eval_comp]
      exact tendsto_comap
    filter_upwards [hc.eventually hg] with y hy
    constructor
    · apply eval_injective
      rw [← eval_comp]
      unfold B
      rw [eval_ofEval]
      exact hy.1
    · have hh := hy.2.tendsto.comp
        (show Tendsto complexPointEval (around y) (𝓝 (complexPointEval y)) from tendsto_comap)
      intro s
      simp only [B,eval_ofEval]
      exact tendsto_eval.mp hh s
  refine ⟨B,?_,?_,?_⟩
  · apply eval_injective
    unfold B
    rw [eval_ofEval,← eval_comp]
    exact hv
  · filter_upwards [h,near_near h] with y hy hy'
    exact ⟨hy.1,hy.2,analytic_section p B y hy.2 (hy'.mono fun _ h' => h'.1)⟩
  · filter_upwards [tendsto_comap.eventually he] with w hw
    apply eval_injective
    unfold B
    rw [eval_ofEval,← eval_comp]
    exact hw

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
