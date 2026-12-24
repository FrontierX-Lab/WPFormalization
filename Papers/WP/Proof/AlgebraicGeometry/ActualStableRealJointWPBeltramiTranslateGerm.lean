import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiObserve

/-! Analytic reconstruction in a translated disk from the two weak derivatives. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

theorem translated_germ {p q : E → Plane} {f : E → ℂ → ℂ} {w : ℂ}
    (hp : AnalyticAt ℝ p x) (hq : AnalyticAt ℝ q x)
    (hd : ∀ᶠ y in 𝓝 x, (p y =ᵐ[volume] dz (f y)) ∧ (q y =ᵐ[volume] dbar (f y)))
    (hh : ∀ᶠ v : E × ℂ in 𝓝 (x, w),
      DifferentiableAt ℂ (f v.1) v.2 ∧ ContDiffAt ℝ 1 (f v.1) v.2) :
    ContDiffAt ℝ ω (fun v : E × ℂ => f v.1 (w + v.2) - f v.1 w) (x, 0) := by
  rw [nhds_prod_eq, Metric.eventually_prod_nhds_iff] at hh
  obtain ⟨s, hs, r, hr, h⟩ := hh
  obtain ⟨δ, hδ, ht⟩ := exists_between (half_pos hr)
  let L : Plane →L[ℝ] Plane :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_left volume w)).toContinuousLinearMap
  let A := extension δ (sample δ)
  let T := ContinuousLinearMap.restrictScalarsL ℂ (Plane × Plane) ℂ ℝ ℝ
  have hf : ContDiffAt ℝ ω (T ∘ A) 0 :=
    T.contDiff.contDiffAt.comp _ ((extension_analytic (sample_continuous δ) 0
      (mem_ball_self hδ)).restrictScalars.contDiffAt)
  have hm : ContDiffAt ℝ ω (fun v : E × ℂ => (T (A v.2)) (L (p v.1), L (q v.1))) (x, 0) :=
    (hf.comp (x, (0 : ℂ)) (f := Prod.snd) contDiffAt_snd).clm_apply
      ((((L.analyticAt _).comp hp).contDiffAt.prodMk ((L.analyticAt _).comp hq).contDiffAt).comp
        (x, (0 : ℂ)) (f := Prod.fst) contDiffAt_fst)
  apply hm.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (hd.and hs),
    continuousAt_snd.eventually (ball_mem_nhds (0 : ℂ) hδ)] with v hv hv'
  let g := fun z => f v.1 (w + z) - f v.1 w
  have hb : ∀ z : ℂ, ‖z‖ ≤ 2 * δ → DifferentiableAt ℂ g z ∧ ContDiffAt ℝ 1 g z := by
    intro z hz
    have hw : dist (w + z) w < r := by rw [dist_eq_norm, add_sub_cancel_left]; linarith
    have ha := h hv.2 hw
    exact ⟨((differentiableAt_comp_add_left _).mpr ha.1).sub_const _,
      (ha.2.comp z (f := fun t => w + t) (contDiffAt_const.add contDiffAt_id)).sub
        contDiffAt_const⟩
  change g v.2 = extension δ (sample δ) v.2 (L (p v.1), L (q v.1))
  refine (observe hδ hb (by simp [g]) ?_ ?_ hv').symm
  · refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_left volume w)).trans ?_
    filter_upwards [(measurePreserving_add_left volume w).quasiMeasurePreserving.ae hv.1.1]
      with z hz
    exact hz.trans (by simp only [g, dz, fderiv_sub_const, fderiv_comp_add_left])
  · refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_left volume w)).trans ?_
    filter_upwards [(measurePreserving_add_left volume w).quasiMeasurePreserving.ae hv.1.2]
      with z hz
    exact hz.trans (by simp only [g, dbar, fderiv_sub_const, fderiv_comp_add_left])

end WP.Analysis.PlanarRegularity.Beltrami
