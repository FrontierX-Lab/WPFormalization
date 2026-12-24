import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistCorrection

/-! Averaging phase corrections over a finite family of commuting short waist flows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
variable {x : E}
local notation "A" => I → ℝ
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


omit [LocallyCompactSpace E] in
theorem waist_clamp {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ b : E → E, Continuous b ∧ (∀ y, b y ∈ U) ∧ ∀ᶠ y in 𝓝 x, b y = y := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let d := fun y => max r ‖y - x‖
  have hd (y : E) : 0 < d y := hr.trans_le (le_max_left _ _)
  have hc : Continuous d := continuous_const.max (continuous_id.sub continuous_const).norm
  refine ⟨fun y => x + (r / d y) • (y - x),
    continuous_const.add ((continuous_const.div hc (fun y => (hd y).ne')).smul
      (continuous_id.sub continuous_const)), ?_, ?_⟩
  · intro y
    apply hs
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (hd y))]
    exact (mul_le_mul_of_nonneg_left (le_max_right r ‖y - x‖) (div_pos hr (hd y)).le).trans_eq
      (div_mul_cancel₀ r (hd y).ne')
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [show d y = r from max_eq_left hy, div_self hr.ne', one_smul, add_sub_cancel]

omit [LocallyCompactSpace E] in
theorem waist_log_regular {H : E → ℂ} (hc : ContinuousAt H x)
    (hf : ContDiffAt ℝ 1 (fun y => Complex.exp (H y)) x) : ContDiffAt ℝ 1 H x := by
  let g := fun y => H y - H x
  have hz : g x = 0 := sub_self _
  have ht : ContDiffAt ℝ 1 (fun y => Complex.exp (g y)) x := by
    simp only [g, Complex.exp_sub]
    exact hf.div_const _
  have hl : ContDiffAt ℂ 1 Complex.log (Complex.exp (g x)) := by
    rw [hz, Complex.exp_zero]
    exact Complex.contDiffAt_log Complex.one_mem_slitPlane
  refine (((hl.restrict_scalars ℝ).comp x ht).add
    (contDiffAt_const (c := H x))).congr_of_eventuallyEq ?_
  filter_upwards [phase_log (c := g) (hc.sub continuousAt_const) hz] with y hy
  change H y = Complex.log (Complex.exp (g y)) + H x
  rw [hy, show g y = H y - H x from rfl, sub_add_cancel]

omit [LocallyCompactSpace E] [DecidableEq I] in
theorem waist_log {w : E → (A) → ℂ}
    (h : ∀ᶠ y in 𝓝 x, ∀ u, ContDiffAt ℝ 1 (uncurry w) (y, u) ∧ w y u ≠ 0) :
    ∃ H : E → (A) → ℂ, Continuous (uncurry H) ∧
      (∀ᶠ y in 𝓝 x, ∀ u, Complex.exp (H y u) = w y u) ∧
      ∀ u, ContDiffAt ℝ 1 (uncurry H) (x, u) := by
  obtain ⟨b, hb, hb', hb₀⟩ := waist_clamp h
  let f := fun p : E × (A) => w (b p.1) p.2
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun p =>
    ((hb' p.1 p.2).1.continuousAt.comp
      (f := fun z : E × (A) => (b z.1, z.2))
      ((hb.comp continuous_fst).prodMk continuous_snd).continuousAt)
  have hn (p : E × (A)) : f p ≠ 0 := (hb' _ _).2
  obtain ⟨G, ⟨_, hg⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f, hc⟩ : C(E × (A), ℂ)) (a₀ := (x, 0)) (e₀ := Complex.log (f (x, 0)))
    (Complex.exp_log (hn _)) hn
  have he : ∀ᶠ y in 𝓝 x, ∀ u, Complex.exp (G (y, u)) = w y u := by
    filter_upwards [hb₀] with y hy u
    exact (show Complex.exp (G (y, u)) = w (b y) u from congrFun hg _).trans (by rw [hy])
  refine ⟨fun y u => G (y, u), G.continuous, he, ?_⟩
  intro u
  apply waist_log_regular G.continuous.continuousAt
  refine (h.self_of_nhds u).1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually he] with p hp
  exact hp p.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
