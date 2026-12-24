import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPChartDensity

/-! Smooth choices of logarithmic derivative give the fibrewise oriented hyperbolic frame. -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {p : ℂ} {q : ℂ → ℂ} {J : E →L[ℝ] E} {φ : E × ℂ → ℝ}
    {v : E} {A : ℝ × ℂ → SL₂}
local notation "D₀" => (ver E 1, ver E Complex.I)

def FrameReading (φ : E × ℂ → ℝ) (g l : E × ℂ → ℂ) (y : E × ℂ) : Prop :=
  SmoothAt g y ∧ SmoothAt l y ∧ 0 < (g y).im ∧
  HasDerivAt (fun z => g (y.1, z)) (Complex.exp (l y)) y.2 ∧
  DifferentiableAt ℂ (fun z => l (y.1, z)) y.2 ∧ φ y = chartDensity (l y) (g y).im

theorem fixed_reading {u : E × ℂ} {g : E × ℂ → ℂ}
    (hi : ∀ᶠ y in 𝓝 u, SmoothAt g y ∧ PullMetric (φ y) (fun z => g (y.1, z)) y.2) :
    ∃ l, ∀ᶠ y in 𝓝 u, FrameReading φ g l y := by
  let D := dz D₀ g
  have hn : D u ≠ 0 := by
    obtain ⟨hs, ht⟩ := hi.self_of_nhds
    rw [show D u = _ from (vertical_hol hs ht.2.1).2]
    exact derivative_ne ht
  obtain ⟨b, hb⟩ := log_branch hn
  have ht := (dz_smooth hi.self_of_nhds.1 D₀).continuousAt.tendsto
  refine ⟨b ∘ D, ?_⟩
  filter_upwards [hi.eventually_nhds, ht.eventually hb] with y hy hy'
  obtain ⟨hs, hm⟩ := hy.self_of_nhds
  obtain ⟨hd, he⟩ := hy'
  let f : ℂ → ℂ := fun z => g (y.1, z)
  have hu : Tendsto (fun z => (y.1, z)) (𝓝 y.2) (𝓝 y) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hv : ∀ᶠ z in 𝓝 y.2, DifferentiableAt ℂ f z ∧ D (y.1, z) = deriv f z := by
    filter_upwards [hu.eventually hy] with z hz
    exact ⟨hz.2.2.1, (vertical_hol hz.1 hz.2.2.1).2⟩
  have hl : Complex.exp ((b ∘ D) y) = deriv f y.2 := he.trans hv.self_of_nhds.2
  refine ⟨hs, (hd.restrict_scalars ℝ).comp y (dz_smooth hs D₀), hm.1, ?_, ?_, pull_density hm hl⟩
  · rw [hl]
    exact hm.2.1.hasDerivAt
  have hd' : DifferentiableAt ℂ (fun z => D (y.1, z)) y.2 :=
    (fibre_second (hv.mono fun _ h => h.1)).congr_of_eventuallyEq (hv.mono fun _ h => h.2)
  exact (hd.differentiableAt (by simp)).comp (f := fun z => D (y.1, z)) y.2 hd'

theorem frame_reading {u : E × ℂ} (h : HalfPlaneMetric φ u) :
    ∃ g l, ∀ᶠ y in 𝓝 u, FrameReading φ g l y := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fixed_reading hg⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
