import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopedPath

/-! A single projective motion on a developing chart for all temporal and spatial directions. -/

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

variable {d : ℕ} {x : Model d} {p : ℂ} {q : ℂ → ℂ} {J : Model d →L[ℝ] Model d}
    {φ : Model d × ℂ → ℝ} {g : Model d × ℂ → ℂ}

theorem developed_flow (J : Model d →L[ℝ] Model d) (hs : ContDiff ℝ ∞ φ)
    (hq : ∀ᶠ z in 𝓝 p, SmoothAt q z) (h : Physical.Liouville.Charts φ g (x, q p)) :
    ∃ m : PSL2, ∀ v, ∃ A, LocalFrame (developedPath J φ g x q v) p A ∧
      proj (A (0, p)) = m ∧ HorizontalFlow J φ v x q p A := by
  obtain ⟨l, hl⟩ := fixed_reading (φ := φ) (g := g) h
  refine ⟨proj (halfFrame (g (x, q p)) (branchAngle (l (x, q p)) 0)), fun v => ?_⟩
  exact ⟨_, developed_local hs hq hl, congrArg proj frame_initial, frame_horizontal hs hq hl⟩

theorem developed_derivative (J : Model d →L[ℝ] Model d) (hs : ContDiff ℝ ∞ φ)
    (hq : ∀ᶠ z in 𝓝 p, SmoothAt q z) (h : Physical.Liouville.Charts φ g (x, q p)) :
    ∃ m : PSL2, ∀ v, let U := developedPath J φ g x q v
      Jet (U p) (velocityField U p) ∧ ContDiffAt ℝ ∞ (velocityField U) p ∧
      ∀ w, fderiv ℝ (velocityField U) p w =
        act m (deformation J φ v (x, q p) (fderiv ℝ q p w)) := by
  obtain ⟨m, hm⟩ := developed_flow J hs hq h
  refine ⟨m, fun v => ?_⟩
  obtain ⟨A, ha, hp, hh⟩ := hm v
  refine ⟨field_jet ha, field_smooth ha, fun w => ?_⟩
  have he := hyperbolic_chart hs (metric_of_chart h)
  have hd := flow_derivative hs (hq.self_of_nhds.differentiableAt (by simp)) hh w
  have hc := horizontal_connection hs ha.self_of_nhds.1 hd
  rw [connection_derivative ha, hp, (cartan_variation hs he hc).deriv]

def frameGradient (J : Model d →L[ℝ] Model d) (φ : Model d × ℂ → ℝ)
    (g : Model d × ℂ → ℂ) (x v : Model d) (p : ℂ) : ℂ → Mat :=
  fderiv ℝ (velocityField (developedPath J φ g x id v)) p

theorem developed_trace (J : Model d →L[ℝ] Model d) (hs : ContDiff ℝ ∞ φ)
    (h : Physical.Liouville.Charts φ g (x, p)) (u v : Model d) :
    traceWedge (frameGradient J φ g x u p) (frameGradient J φ g x v p) =
      traceWedge (deformation J φ u (x, p)) (deformation J φ v (x, p)) := by
  obtain ⟨m, hm⟩ := developed_derivative (q := id) J hs
    (Eventually.of_forall fun _ => contDiffAt_id) h
  have he (w : Model d) (z : ℂ) : frameGradient J φ g x w p z =
      act m (deformation J φ w (x, p) z) := by
    exact (hm w).2.2 z |>.trans (by rw [fderiv_id]; rfl)
  rw [traceWedge, he, he, he, he, trace_act, trace_act]
  rfl

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
