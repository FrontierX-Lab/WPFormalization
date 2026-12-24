import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceCuspMass

/-! After subtracting the integer order, the residual logarithm has finite cusp mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open Physical.Holonomy.Goldman.Periods.Filling
open Plane

namespace Surface.Genus
variable {f g w : ℂ → ℝ} {z : ℂ} {r : ℝ}

def logValue (u : ℂ → ℂ) (z : ℂ) : ℝ := Real.log (Complex.normSq (u z))
def remainder (u : ℂ → ℂ) (f : ℂ → ℝ) (m : ℝ) :=
  logValue u - f - m • logSquare

variable {u : ℂ → ℂ} {m : ℝ}

theorem log_smooth (hu : AnalyticAt ℂ u z) (hn : u z ≠ 0) :
    ContDiffAt ℝ ∞ (logValue u) z :=
  (Drop.norm_square hu).log (Complex.normSq_pos.mpr hn).ne'

theorem power_log {v : ℂ → ℂ} {d : ℤ} (hz : z ≠ 0) (hv : v z ≠ 0)
    (h : u z = z ^ d * v z) :
    logValue u z = (d : ℝ) * logSquare z + logValue v z := by
  rw [logValue, h, map_mul, map_zpow₀, Real.log_mul
    (zpow_ne_zero _ (Complex.normSq_pos.mpr hz).ne') (Complex.normSq_pos.mpr hv).ne',
    Real.log_zpow, Complex.normSq_eq_norm_sq z]
  rfl

theorem remainder_integrable {d : ℤ}
    (hu : ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z = z ^ d * v z)
    (hf : (m = d ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ f z) ∨
      (m = (d : ℝ) + 1 ∧ ∃ r > 0, CompleteDisk r f)) :
    (∃ s > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * remainder u f m z) (ball 0 s)) ∧
      (∃ s > 0, IntegrableOn (fun z => Real.exp (f z)) (ball 0 s)) := by
  obtain ⟨v, ha, hn, h⟩ := hu
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (logValue v) z :=
    (ha.eventually_analyticAt.and (ha.continuousAt.eventually_ne hn)).mono fun _ h' =>
      (log_smooth h'.1 h'.2).continuousAt
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      logValue u z = (d : ℝ) * logSquare z + logValue v z := by
    filter_upwards [eventually_nhdsWithin_iff.mp h, ha.continuousAt.eventually_ne hn]
      with z hz hv hh
    exact power_log hh hv (hz hh)
  rcases hf with ⟨rfl, hf⟩ | ⟨rfl, r, hr, hf⟩
  · have hj := hf.mono fun _ hz => hz.continuousAt
    have hh' : ∀ᶠ y in 𝓝 (0 : ℂ), ContinuousAt (fun z => logValue v z - f z) y :=
      (hc.and hj).mono fun _ h' => h'.1.sub h'.2
    have hd := mass_regular hh' hj
    refine ⟨mass_congr hd.1 ?_, ?_⟩
    · filter_upwards [he] with z hz hn'
      simp only [remainder, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz hn']
      ring
    obtain ⟨s, hs, hi⟩ := (mass_regular (f := (1 : ℂ → ℝ))
      (Eventually.of_forall fun _ => continuousAt_const) hj).2
    exact ⟨s, hs, by simpa using hi⟩
  obtain ⟨hi, hj⟩ := cusp_integrable hr hf
  refine ⟨mass_congr (add_mass (mass_regular hc hc).1 hi) ?_, hj⟩
  filter_upwards [he] with z hz hn'
  simp only [remainder, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz hn']
  ring

end Surface.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
