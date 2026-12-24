import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistMiddle

/-! The actual marked metric pulled back to the normalized half-plane. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {hr : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families hr)}
local notation "Y₀" u:max => Pieces.curve (domains hr) i (c₀ u)

local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains hr).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow hr i x)


open Drop Drop.Genus Pieces.Moving Pieces.Moving.FibreIntegral Relative
open scoped Matrix.Norms.Elementwise

local notation "Jₙ" => Hermitian.J (WP.dimension g n)
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension g n) v
variable (S : System (Drop.forget hr) ((domains hr).curve i (complexify (WP.dimension g n) x)))
  (k : Fin S.size)
local notation "φ" => leafLog (markedMetric hr) (And.left (MarkedFlow.valid flow)) S k
local notation "R" => diskChart hr (Y₀ x) (S.disk k)

open Physical.Holonomy.Goldman.Periods.Reflection

local notation "t" => MarkedFlow.waistCoord flow S k
variable {A T : SL(2, ℝ)} {w : ℂ}
local notation "a₀" => c₀ x

local notation "i₀" => UpperHalfPlane.I

theorem axis_norm (B : SL₂) : ‖axisInput B‖ = (B • i₀).im := by
  have he := UpperHalfPlane.im_smul_eq_div_normSq (B : GL (Fin 2) ℝ) i₀
  have hh : (B : GL (Fin 2) ℝ).det.val = 1 := by simp
  rw [hh,abs_one,one_mul,UpperHalfPlane.I_im,one_div,Complex.normSq_eq_norm_sq] at he
  rw [axisInput,norm_mul,norm_inv,norm_pow,Complex.norm_I,mul_one]
  exact he.symm

theorem MarkedFlow.waist_exp_metric (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hw : w ∈ flow.waistOpen S k T) :
    2 * Real.exp (φ (a₀, t T w)) * ‖deriv (t T) w‖ ^ 2 * w.im ^ 2 = 1 := by
  obtain ⟨g,hg,hφ,hp,_⟩ := flow.waist_reads S k hc ht hw
  let z : ℍ := ⟨w,hw.1⟩
  let B := mirrorSL (halfFrame w 0)
  have hb : B • i₀ = z := waist_frame_point z 0
  have hb' : axisMap B Complex.I = w := by rw [axis_map_I,hb]
  have hq : g (a₀, t T w) = (↑((A * B) • i₀) : ℂ) := by
    rw [hp.self_of_nhds,mul_smul,hb,← show (z : ℂ) = w from rfl,
      UpperHalfPlane.ofComplex_apply]
  have hE := flow.waist_coord_analytic S k hw
  have hd : deriv (fun y => g (a₀, y)) (t T w) * (deriv (t T) w * axisInput B) =
      axisInput (A * B) := by
    rw [← hb']
    apply axis_map_jet A B
    · rw [hb']; exact hp
    · rw [hb']; exact hg.self_of_nhds.2.2.1
    rw [hb']; exact hE.differentiableAt
  have hn := congrArg (fun a : ℂ => ‖a‖ ^ 2) hd
  rw [norm_mul,norm_mul,axis_norm,axis_norm,hb,mul_pow,mul_pow] at hn
  have hm : 2 * Real.exp (poincareLog g (a₀, t T w)) * (g (a₀, t T w)).im ^ 2 =
      Complex.normSq (deriv (fun y => g (a₀, y)) (t T w)) := hg.self_of_nhds.pull.2.2
  rw [hq,Complex.normSq_eq_norm_sq] at hm
  rw [← hm,← hφ.self_of_nhds] at hn
  apply mul_right_cancel₀ (pow_ne_zero 2 ((A * B) • i₀).im_pos.ne')
  change 2 * Real.exp (φ (a₀, t T w)) * ‖deriv (t T) w‖ ^ 2 * z.im ^ 2 * _ = _
  rw [show (↑((A * B) • i₀) : ℂ).im = ((A * B) • i₀).im from rfl] at hn
  linear_combination hn

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
