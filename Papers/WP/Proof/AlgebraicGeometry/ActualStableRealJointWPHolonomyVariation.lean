import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFramePath

/-! Recover the Beltrami tensor by differentiating the actual projective frame. -/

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

theorem frame_variation (J : E →L[ℝ] E) (v : E) (hs : ContDiff ℝ ∞ φ)
    (hq : ∀ᶠ z in 𝓝 p, SmoothAt q z) (h : ∀ᶠ y in 𝓝 (x, q p), FrameReading φ g l y)
    (he : Equation D₀ (asComplex φ) (x, q p)) (w : ℂ) :
    fderiv ℝ (velocityField (framePath J φ g l x q v)) p w =
      act (proj (halfFrame (g (x, q p)) (branchAngle (l (x, q p)) 0)))
        (deformation J φ v (x, q p) (fderiv ℝ q p w)) := by
  have hm := frame_local (J := J) (v := v) hs hq h
  have hh := frame_horizontal (J := J) (v := v) hs hq h
  have hd := flow_derivative hs (hq.self_of_nhds.differentiableAt (by simp)) hh w
  have hc := horizontal_connection hs hm.self_of_nhds.1 hd
  rw [connection_derivative hm, frame_initial, (cartan_variation hs he hc).deriv]

theorem local_holonomy (J : E →L[ℝ] E) (hs : ContDiff ℝ ∞ φ)
    (hq : ∀ᶠ z in 𝓝 p, SmoothAt q z) (h : HalfPlaneMetric φ (x, q p)) :
    ∃ U : E → ℂ → ℝ → PSL2, ∀ᶠ z in 𝓝 p, ∃ m : PSL2, ∀ v : E,
      U v z 0 = m ∧ Jet (U v z) (velocityField (U v) z) ∧
      ContDiffAt ℝ ∞ (velocityField (U v)) z ∧ ∀ w, fderiv ℝ (velocityField (U v)) z w =
        act m (deformation J φ v (x, q z) (fderiv ℝ q z w)) := by
  obtain ⟨g, l, hr⟩ := frame_reading h
  have ht : Tendsto (fun z => (x, q z)) (𝓝 p) (𝓝 (x, q p)) :=
    (continuousAt_const.prodMk hq.self_of_nhds.continuousAt).tendsto
  refine ⟨framePath J φ g l x q, ?_⟩
  filter_upwards [hq.eventually_nhds, ht.eventually hr.eventually_nhds,
    ht.eventually (hyperbolic_chart hs h).near] with z hz hy he
  refine ⟨proj (halfFrame (g (x, q z)) (branchAngle (l (x, q z)) 0)), fun v => ?_⟩
  have hm := frame_local (J := J) (v := v) hs hz hy
  exact ⟨congrArg proj frame_initial, field_jet hm, field_smooth hm, frame_variation J v hs hz hy
    he⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
