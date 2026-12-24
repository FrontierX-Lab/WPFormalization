import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMovingFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLinearFlow

/-! Horizontal first jets determine a moving special-linear frame with fixed initial value. -/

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

def frameMap (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (g l : E × ℂ → ℂ)
    (x : E) (q : ℂ → ℂ) (v : E) :=
  let L := lift D₀ (basePair J v) (asComplex φ)
  movingFrame x v g l (drift L x q) (phaseDrift (dz D₀ L) x q)

def framePath (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (g l : E × ℂ → ℂ)
    (x : E) (q : ℂ → ℂ) (v : E) (p : ℂ) (t : ℝ) :=
  proj (frameMap J φ g l x q v (t, p))

theorem frame_initial :
    frameMap J φ g l x q v (0, p) =
      halfFrame (g (x, q p)) (branchAngle (l (x, q p)) 0) := by
  simp [frameMap, movingFrame, flowPosition, drift, phaseDrift]

theorem frame_local (hs : ContDiff ℝ ∞ φ) (hq : ∀ᶠ z in 𝓝 p, SmoothAt q z)
    (h : ∀ᶠ y in 𝓝 (x, q p), FrameReading φ g l y) :
    LocalFrame (framePath J φ g l x q v) p (frameMap J φ g l x q v) := by
  have ht : Tendsto (fun z => (x, q z)) (𝓝 p) (𝓝 (x, q p)) :=
    (continuousAt_const.prodMk hq.self_of_nhds.continuousAt).tendsto
  filter_upwards [hq, ht.eventually h] with z hz hy
  refine ⟨?_, 1, Eventually.of_forall fun t => mul_one _⟩
  have hl : SmoothAt L₀ (x, q z) := lift_smooth (asComplex_smooth hs.contDiffAt) _ _
  apply movingFrame_smooth (φ := φ) (drift_smooth hl hz) (framePhase_smooth (dz_smooth hl D₀) hz)
  simp only [flowPosition, drift, zero_smul, add_zero]
  exact hy

theorem frame_horizontal (hs : ContDiff ℝ ∞ φ) (hq : ∀ᶠ z in 𝓝 p, SmoothAt q z)
    (h : ∀ᶠ y in 𝓝 (x, q p), FrameReading φ g l y) :
    HorizontalFlow J φ v x q p (frameMap J φ g l x q v) := by
  have hl (z : ℂ) : SmoothAt L₀ (x, q z) := lift_smooth (asComplex_smooth hs.contDiffAt) _ _
  have hf := drift_smooth (hl p) hq.self_of_nhds
  have hc := framePhase_smooth (dz_smooth (hl p) D₀) hq.self_of_nhds
  refine ⟨_, _, hf, hc, by simp [phaseDrift], Eventually.of_forall fun _ => by simp [drift],
    hq.mono fun z hz => drift_velocity (hl z) hz,
    hq.mono fun z hz => phase_velocity (dz_smooth (hl z) D₀) hz, ?_⟩
  have hp := position_smooth x v hf
  have ht := (continuous_id.prodMk (continuous_const (y := p))).tendsto (0 : ℝ)
  have hu : Tendsto (fun s : ℝ => flowPosition x v (drift L₀ x q) (s, p))
      (𝓝 0) (𝓝 (x, q p)) := by
    have hw := hp.continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, flowPosition, drift, id_eq, zero_smul, add_zero] using hw
  filter_upwards [hu.eventually h.eventually_nhds] with s hs'
  apply movingFrame_model _ hs'
  have hg : SmoothAt (fun a : ℝ × ℂ => q a.2) (s, p) := hq.self_of_nhds.comp _ contDiffAt_snd
  have he : SmoothAt (fun a : ℝ × ℂ => L₀ (x, q a.2)) (s, p) :=
    (hl p).comp (f := fun a => (x, q a.2)) (s, p) (contDiffAt_const.prodMk hg)
  exact hg.add (contDiffAt_fst.smul he)

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
