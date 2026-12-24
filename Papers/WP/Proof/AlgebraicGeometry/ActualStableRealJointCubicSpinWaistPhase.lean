import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistAxis

/-! The phase of the developing derivative at the actual upper-half-plane frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open scoped UpperHalfPlane
local notation "SL₂" => SL(2, ℝ)

open Pieces.Moving
variable {d : ℕ} {x v : Model d} {p : ℂ} {g h : Model d × ℂ → ℂ}
local notation "W₀" => (ver (Model d) 1, ver (Model d) Complex.I)
local notation "X" => Model d

theorem marked_axis_derivative (J : Model d →L[ℝ] Model d)
    (h : ∀ᶠ y in 𝓝 (x, p), RegularMap g y) (u : X) :
    ∃ b : ℂ, HasDerivAt (fun z => g (x, z)) (Complex.exp b) p ∧
      poincareLog g (x, p) = chartDensity b (g (x, p)).im ∧
      ∀ w, fderiv ℝ (markedCurrent J g x u) p w =
      mirror (act (proj (halfFrame (g (x, p)) (branchAngle b 0)))
        (deformation J (poincareLog g) u (x, p) w)) := by
  obtain ⟨f, hs, hd, he⟩ := map_extension h
  obtain ⟨l, hl⟩ := fixed_reading (φ := f) (g := g) hd
  have hq : ∀ᶠ z in 𝓝 p, SmoothAt (id : ℂ → ℂ) z :=
    Eventually.of_forall fun _ => contDiffAt_id
  have ha := developed_local (J := J) (v := u) hs hq hl
  have hh := frame_horizontal (J := J) (v := u) hs hq hl
  have hk := hyperbolic_chart hs (metric_of_chart hd)
  have hv := velocity_germ (q := id) J g u he (continuousAt_id (x := p))
  let L := mirror.toContinuousLinearMap
  have h₀ : markedCurrent J g x u = L ∘ velocityField (intrinsicPath J g x id u) := rfl
  have hl' : ContDiffAt ℝ ∞ (velocityField (intrinsicPath J g x id u)) p :=
    (field_smooth ha).congr_of_eventuallyEq hv.symm
  obtain ⟨_,_,_,hl₁,_,hl₂⟩ := hl.self_of_nhds
  refine ⟨l (x, p), hl₁, he.self_of_nhds.symm.trans hl₂, fun w => ?_⟩
  rw [h₀, fderiv_comp p L.differentiableAt (hl'.differentiableAt (by simp)), L.fderiv,
    ContinuousLinearMap.comp_apply, intrinsicPath, ← hv.fderiv_eq]
  have hj := flow_derivative hs (hq.self_of_nhds.differentiableAt (by simp)) hh w
  have hc := horizontal_connection hs ha.self_of_nhds.1 hj
  rw [connection_derivative ha, frame_initial, (cartan_variation hs hk hc).deriv,
    fderiv_id, deformation, deformation, (beltrami_germ he W₀ (basePair J u)).self_of_nhds]
  rfl

open scoped ComplexConjugate
local notation "i₀" => UpperHalfPlane.I

theorem marked_axis_trace (J : Model d →L[ℝ] Model d)
    (h : ∀ᶠ y in 𝓝 (x, p), RegularMap g y) (u : X) (P : SL₂) (w c : ℂ)
    (hg : g (x, p) = (↑(P • i₀) : ℂ))
    (hw : deriv (fun z => g (x, z)) p * w = (axisDenom P ^ 2)⁻¹ * Complex.I) :
    trace (generator P) (fderiv ℝ (markedCurrent J g x u) p (w * c)) =
      2 * (conj (area (asComplex (poincareLog g)) (x, p) *
        Physical.Liouville.tangent J (poincareLog g) u (x, p)) * w ^ 2 * c).re := by
  obtain ⟨l,hl,ht,hθ⟩ := marked_axis_derivative J h u
  rw [hl.deriv] at hw
  rw [hg] at ht
  rw [hθ,hg,area_ofReal]
  change trace (generator P)
    (mirror (act (proj (halfFrame _ _))
      (Physical.Liouville.beta (poincareLog g (x, p))
        (Physical.Liouville.tangent J (poincareLog g) u (x, p))
        (w * c)))) = _
  rw [ht]
  exact axis_frame_trace P l w _ c hw

end Physical.Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
