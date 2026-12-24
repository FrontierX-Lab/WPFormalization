import Papers.WP.Proof.Spectral.CompactPositiveMinmax.ChartVolume
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.CompactGreen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X] (G : ConformalRealization X)

/-- The zero eigenspace consists of constants for the actual connected
compact carrier and the original conformal gradient and positive area. -/
theorem compact_normal_harmonic_constant {f : X → ℝ} (hf : IsSmoothRealFunction X G f)
    (hZero : ∀ p, positiveLaplacianValue X G f p = 0) : ∃ c : ℝ, ∀ p, f p = c := by
  let _ := G.charts
  let _ := G.analytic
  let _ := normal_area_isOpenPosMeasure X G
  let E := gradientPairDensity X G f f
  have hE : Continuous E := normal_gradientPair_continuous X G hf hf
  have hInt : Integrable E X.measure :=
    hE.integrable_of_hasCompactSupport (isClosed_tsupport E).isCompact
  have hTotal : (∫ p, E p ∂X.measure) = 0 := by
    rw [(compact_conformal_green_proved X G f f hf hf).2.2]
    simp [hZero]
  have hAe : E =ᵐ[X.measure] (0 : X → ℝ) :=
    (integral_eq_zero_iff_of_nonneg (fun p => gradientPairDensity_self_nonneg X G f p) hInt).mp hTotal
  have hEzero (p : X) : E p = 0 := by
    have hEq : E =ᵐ[X.measure.restrict univ] (fun _ : X ↦ (0 : ℝ)) := by
      rw [Measure.restrict_univ]
      exact hAe
    exact Measure.eqOn_open_of_ae_eq hEq isOpen_univ hE.continuousOn
      continuous_const.continuousOn (mem_univ p)
  have hDerivative (i : ℕ) (z : ℂ) (hz : z ∈ (G.atlas.chart i).target) :
      fderiv ℝ (fun q => f ((G.atlas.chart i).symm q)) z = 0 := by
    let e := G.atlas.chart i
    let L := fderiv ℝ (fun q => f (e.symm q)) z
    have hD := gradientPairDensity_in_chart X G hf hf i (e.map_target hz)
    change E (e.symm z) = _ at hD
    rw [hEzero, e.right_inv hz] at hD
    change 0 = (L 1 * L 1 + L Complex.I * L Complex.I) / G.weight.weight i z at hD
    have hSq := (div_eq_zero_iff.mp hD.symm).resolve_right (G.weight.positive i z hz).ne'
    have h1 : L 1 = 0 := by nlinarith [sq_nonneg (L Complex.I)]
    have hI : L Complex.I = 0 := by nlinarith [sq_nonneg (L 1)]
    apply ContinuousLinearMap.ext
    intro v
    change L v = 0
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    calc
      L v = L (v.re • (1 : ℂ) + v.im • Complex.I) := congrArg L hv
      _ = 0 := by rw [map_add, map_smul, map_smul, h1, hI, smul_zero, smul_zero, add_zero]
  have hGerm (p : X) : f =ᶠ[𝓝 p] (fun _ => f p) := by
    obtain ⟨i, hp⟩ := G.atlas.cover p
    let e := G.atlas.chart i
    let z := e p
    have hz : z ∈ e.target := e.map_source hp
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp e.open_target z hz
    let B := ball z r
    have hConst : ∀ w ∈ B, f (e.symm w) = f p := by
      intro w hw
      have h := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
        ((hf.2 i).differentiableOn (by simp) |>.mono hB) (fun q hq => hDerivative i q (hB hq))
        hw (mem_ball_self hr)
      change f (e.symm w) = f (e.symm (e p)) at h
      rwa [e.left_inv hp] at h
    have hpB : p ∈ e.source ∩ e ⁻¹' B := ⟨hp, mem_ball_self hr⟩
    filter_upwards [(e.isOpen_inter_preimage isOpen_ball).mem_nhds hpB] with q hq
    exact (congrArg f (e.left_inv hq.1)).symm.trans (hConst (e q) hq.2)
  let Z := {p : X | f p = f X.root}
  have hZO : IsOpen Z := isOpen_iff_mem_nhds.2 (fun p hp => (hGerm p).mono (fun q h => h.trans hp))
  have hZC : IsClosed Z := isClosed_eq hf.1 continuous_const
  have hAll : Z = univ := IsClopen.eq_univ ⟨hZC, hZO⟩ ⟨X.root, rfl⟩
  exact ⟨f X.root, fun p => show p ∈ Z from hAll ▸ mem_univ p⟩

end WP.V5.Spectral.NormalWeakH1
