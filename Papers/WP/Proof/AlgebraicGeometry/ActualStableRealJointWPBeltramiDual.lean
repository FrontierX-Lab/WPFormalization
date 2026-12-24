import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiZero

/-! Annihilators of either complex derivative are trivial in L². -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

private theorem translate (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x : ℂ) :
    ∃ u : Test, ∀ t v, fderiv ℝ u.val t v = (fderiv ℝ g (x - t) v : ℂ) := by
  let h := fun t : ℂ => x - t
  refine ⟨⟨fun t => -ofRealCLM (g (h t)), ?_, ?_⟩, ?_⟩
  · exact (ofRealCLM.contDiff.comp (hg.comp (contDiff_const.sub contDiff_id))).neg
  · exact (hc.comp_homeomorph (Homeomorph.subLeft x)).comp_left
      (g := fun y => -ofRealCLM y) (by simp)
  intro t v
  have h₁ := (hasFDerivAt_const x t (𝕜 := ℝ)).sub (hasFDerivAt_id t)
  have h₂ := ((hg.differentiable (by simp) (x - t)).hasFDerivAt.comp t h₁)
  have h₃ := ((ofRealCLM.hasFDerivAt).comp t h₂).neg
  change fderiv ℝ (-(ofRealCLM ∘ g ∘ HSub.hSub x)) t v = _
  rw [h₃.fderiv]
  simp

theorem hol_orthogonal (f : Plane) (h : ∀ u, ⟪hol u, f⟫_ℂ = 0) : f = 0 := by
  have hh : WeakHolomorphic f := by
    intro g hg hc x
    obtain ⟨u, hu⟩ := translate g hg hc x
    refine Eq.trans ?_ (h u)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hol_ae u] with t ht
    rw [ht, RCLike.inner_apply', dz, hu, hu]
    simp
  apply Lp.ext
  filter_upwards [weak_zero (Lp.memLp f) hh, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)]
    with x hx hx' using hx.trans hx'.symm

theorem anti_orthogonal (f : Plane) (h : ∀ u, ⟪f, anti u⟫_ℂ = 0) : f = 0 := by
  have hh : WeakHolomorphic (star (f : ℂ → ℂ)) := by
    intro g hg hc x
    obtain ⟨u, hu⟩ := translate g hg hc x
    refine Eq.trans ?_ (h u)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [anti_ae u] with t ht
    rw [ht, RCLike.inner_apply, dbar, hu, hu]
    rfl
  apply Lp.ext
  filter_upwards [weak_zero (Lp.memLp f).star hh, Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)]
    with x hx hx'
  exact (star_eq_zero.mp hx).trans hx'.symm

end WP.Analysis.PlanarRegularity.Beltrami
