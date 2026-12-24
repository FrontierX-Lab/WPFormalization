import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourSquare

/-! The curvature identity in every pair of directions on the product chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary


open Physical.Liouville Relative
variable {d : ℕ}
local notation "B" => Model d × ℂ
local notation "J" => Hermitian.J d
local notation "K" => prodJ (J)
variable {p : Model d × ℂ} {f q : Model d × ℂ → ℝ}

theorem total_germ (h : f =ᶠ[𝓝 p] q) (u v : B) :
    hessian K f u v p = hessian K q u v p := by
  have hd (w : B) : dir w f =ᶠ[𝓝 p] dir w q :=
    h.eventuallyEq_nhds.mono fun _ he =>
      congrArg (fun a : B →L[ℝ] ℝ => a w) (he.fderiv_eq (𝕜 := ℝ))
  simp only [hessian, dir, (hd (K v)).fderiv_eq (𝕜 := ℝ), (hd (K u)).fderiv_eq (𝕜 := ℝ)]

theorem total_logarithmic {c : B → ℂ}
    (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ q y)
    (hc : AnalyticAt ℂ c p) (hn : c p ≠ 0)
    (he : ∀ᶠ y in 𝓝 p, q y = Real.log (Complex.normSq (c y) / (2 * Real.exp (f y))))
    (u v : B) : hessian K q u v p = -hessian K f u v p := by
  obtain ⟨φ, hs, hφ⟩ := extend_germ hf
  obtain ⟨w, hw, h'w⟩ := extend_germ hg
  have h₀ : ∀ᶠ y in 𝓝 p, w y = Real.log (Complex.normSq (c y) / (2 * Real.exp (φ y))) := by
    filter_upwards [he, hφ, h'w] with y hy hy' hw'
    rw [hw', hy, hy']
  rw [← total_germ h'w, ← total_germ hφ]
  let b : ℂ := Real.sqrt 2
  have hb : Complex.normSq b = 2 := by
    rw [show b = (Real.sqrt 2 : ℂ) from rfl, Complex.normSq_ofReal]
    exact (pow_two (Real.sqrt 2)).symm.trans (Real.sq_sqrt (by norm_num))
  have hn' : c p / b ≠ 0 := div_ne_zero hn (Complex.normSq_pos.mp (by rw [hb]; norm_num))
  have hg : Physical.Liouville.Gauge K (-φ) w id p := by
    apply gauge_of_unit (c := fun y => c y / b) hc.div_const hn'
    filter_upwards [h₀,hc.continuousAt.eventually_ne hn] with y hy hy'
    have hi := (Complex.normSq_pos.mpr hy').ne'
    rw [id_eq, hy, map_div₀, hb, Real.log_div hi (by norm_num),
      Real.log_div hi (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Pi.neg_apply]
    ring
  have h := gauge_pull hg hs.neg hw (Eventually.of_forall fun _ => contDiffAt_id)
    (Eventually.of_forall fun y t => by rw [fderiv_id]; rfl) u v
  rw [fderiv_id] at h
  rw [hessian_opposite] at h
  exact h.symm

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
