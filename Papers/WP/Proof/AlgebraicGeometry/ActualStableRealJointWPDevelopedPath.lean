import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPProjectiveBranch

/-! The principal-log formula defines a projective frame even across a branch cut. -/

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

variable {g l : E × ℂ → ℂ}
local notation "L₀" => lift (ver E 1, ver E Complex.I) (basePair J v) (asComplex φ)

def developedPath (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (g : E × ℂ → ℂ)
    (x : E) (q : ℂ → ℂ) (v : E) :=
  framePath J φ g (Complex.log ∘ dz D₀ g) x q v

theorem FrameReading.branch {u : E × ℂ} (h : FrameReading φ g l u) (θ : ℝ) :
    proj (halfFrame (g u) (branchAngle (l u) θ)) =
    proj (halfFrame (g u) (branchAngle (Complex.log (dz D₀ g u)) θ)) := by
  obtain ⟨hs, _, hy, hd, _⟩ := h
  have he := (vertical_hol hs hd.differentiableAt).2.trans hd.deriv
  apply branch_projective hy
  rw [he, Complex.exp_log (Complex.exp_ne_zero _)]

theorem developed_local (hs : ContDiff ℝ ∞ φ) (hq : ∀ᶠ z in 𝓝 p, SmoothAt q z)
    (h : ∀ᶠ y in 𝓝 (x, q p), FrameReading φ g l y) :
    LocalFrame (developedPath J φ g x q v) p (frameMap J φ g l x q v) := by
  have ht : Tendsto (fun z => (x, q z)) (𝓝 p) (𝓝 (x, q p)) :=
    (continuousAt_const.prodMk hq.self_of_nhds.continuousAt).tendsto
  filter_upwards [hq, ht.eventually h.eventually_nhds, frame_local (J := J) (v := v) hs hq h]
    with z hz hy hm
  refine ⟨hm.1, 1, ?_⟩
  have hl : SmoothAt L₀ (x, q z) := lift_smooth (asComplex_smooth hs.contDiffAt) _ _
  have hp := position_smooth x v (drift_smooth hl hz)
  have hu : Tendsto (fun s : ℝ => flowPosition x v (drift L₀ x q) (s, z))
      (𝓝 0) (𝓝 (x, q z)) := by
    have hw := hp.continuousAt.tendsto.comp
      ((continuous_id.prodMk (continuous_const (y := z))).tendsto (0 : ℝ))
    simpa only [Function.comp_def, flowPosition, drift, id_eq, zero_smul, add_zero] using hw
  filter_upwards [hu.eventually hy] with s hs'
  rw [mul_one]
  exact hs'.branch ((phaseDrift (dz D₀ L₀) x q) (s, z))

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
