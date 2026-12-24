import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMobiusOrbit

/-! Moving transitions require the same orbit only pointwise. The deck orbit may vary by fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Spectral.FilledWeightCocycle
variable {d : ℕ} {u : Model d × ℂ} {a b : Model d × ℂ → ℂ}
    {F : Model d × ℂ → Model d × ℂ}

theorem orbit_overlap {Γ : Model d → Set SL₂} (hc : ∀ x, (Γ x).Countable)
    (hfst : ∀ y, (F y).1 = y.1) (hf : AnalyticAt ℂ F u)
    (ha : ∀ᶠ y in 𝓝 u, RegularMap a y) (hb : ∀ᶠ y in 𝓝 (F u), RegularMap b y)
    (he : ∀ᶠ y in 𝓝 u, ∃ P ∈ Γ y.1, a y = mobiusComplex P (b (F y))) :
    Physical.Liouville.Overlap F a b u := by
  have hd := ha.and ((hf.continuousAt.eventually hb).and (hf.eventually_analyticAt.and he))
  refine ⟨fibreDerivative F, derivative_analytic hf, ?_⟩
  filter_upwards [hd.eventually_nhds] with y hy
  have ht : Tendsto (fun z => (y.1, z)) (𝓝 y.2) (𝓝 y) :=
    (continuous_const.prodMk continuous_id).tendsto _
  obtain ⟨P, hP⟩ := orbit_germ (u := y) (a := a) (b := b) (hc y.1) hfst (ht.eventually hy)
  exact ⟨P, derivative_fibre hy.self_of_nhds.2.2.1, hP⟩

theorem disk_extension {a : Model d × ℂ → ℂ} {x : Model d} {r : ℝ}
    (h : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ∀ᶠ y in 𝓝 (x, z), RegularMap a y) :
    ∃ f, ContDiff ℝ ∞ f ∧ ∀ z ∈ Metric.ball (0 : ℂ) r, Physical.Liouville.Charts f a (x, z) := by
  let s := ({x} : Set (Model d)) ×ˢ Metric.closedBall (0 : ℂ) r
  have hc : IsCompact s := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hs : ∀ p ∈ s, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (poincareLog a) y := by
    rintro ⟨w, z⟩ ⟨hw, hz⟩
    obtain rfl : w = x := hw
    exact (h z hz).mono fun _ hh => hh.smooth
  obtain ⟨f, hf, _, he⟩ := Relative.local_extension hc (poincareLog a) hs
  refine ⟨f, hf, ?_⟩
  intro z hz
  have hu := Metric.ball_subset_closedBall hz
  filter_upwards [h z hu, he (x, z) ⟨rfl, hu⟩] with y hy heq
  rw [heq]
  exact ⟨hy.1, hy.pull⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
