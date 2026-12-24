import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceResidual

/-! Weighted area is the order plus the integral of the regularized potential. -/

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

theorem local_formula (hw : FibreIntegral.Test w)
    {u : ℂ → ℂ} {m : ℝ} {d : ℤ} (hm : m = 0 ∨ w =ᶠ[𝓝 0] 1)
    (hu : ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z = z ^ d * v z)
    (hf : (m = d ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ f z) ∨
      (m = (d : ℝ) + 1 ∧ ∃ r > 0, CompleteDisk r f))
    (ha : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, AnalyticAt ℂ u y ∧ u y ≠ 0 ∧
      ContDiffAt ℝ ∞ f y ∧ Δ f y = 4 * Real.exp (f y)) :
    IntegrableOn (logValue u - f) (tsupport w) ∧
      (∫ z, w z * Real.exp (f z)) / π = (∫ z, (logValue u - f) z * dd w z) + m := by
  obtain ⟨h₁,h₂⟩ := remainder_integrable hu hf
  have h₃ := mass_weighted hw (fun z hz hn =>
    (ha z hz hn).self_of_nhds.2.2.1.continuousAt.rexp) h₂
  have he : (fun z => w z * dd (remainder u f m) z) =ᵐ[volume]
      fun z => w z * Real.exp (f z) / π := by
    filter_upwards [no_origin] with z hn
    by_cases hz : z ∈ tsupport w
    · obtain ⟨hx,hy,hv,hh⟩ := (ha z hz hn).self_of_nhds
      rw [remainder_laplacian hx hy hn hv hh, mul_div_assoc]
    rw [show w z = 0 from (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds,
      zero_mul, zero_mul, zero_div]
  have hs : ∀ z ∈ tsupport w, z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (remainder u f m) y := by
    intro z hz hn
    filter_upwards [ha z hz hn, eventually_ne_nhds hn] with y hy ht
    exact remainder_regular hy.1 hy.2.1 ht hy.2.2.1
  obtain ⟨hi, hj⟩ := test_integrable hw hs h₁
  obtain ⟨hr, hl⟩ := adjust_integral hw hm hi hj
  refine ⟨hr, ?_⟩
  rw [← hl, ← green_off hw hs h₁ ((h₃.div_const _).congr he.symm),
    integral_congr_ae he, integral_div]

end Surface.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
