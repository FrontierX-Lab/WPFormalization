import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistMiddle

/-! Periodicity of the normalized holomorphic differential by deck equivariance. -/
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

theorem waist_exp_add (w : ℂ) (L : ℝ) :
    waistExp (w + L) = (Real.exp L : ℂ) * waistExp w := by
  rw [waistExp,waistExp,Complex.exp_add,Complex.ofReal_exp]
  ring

theorem waist_exp_pos {w : ℂ} (hw : 0 < (waistExp w).im) (L : ℝ) :
    0 < (waistExp (w + L)).im := by
  rw [waist_exp_add,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact mul_pos (Real.exp_pos _) hw

theorem waist_exp_deriv (w : ℂ) : HasDerivAt waistExp (waistExp w) w :=
  (Complex.hasDerivAt_exp w).mul_const Complex.I

variable {L : ℝ} {d : Deck (Subtype.val (actualWPReference g n hr))}

theorem MarkedFlow.waist_exp_project
    (hd : ∀ u : ℍ, diskRead T (Axial.diagonal L • u) = flow.deck d (diskRead T u))
    (hw : 0 < (waistExp w).im) :
    flow.projection (waistChart T (waistExp (w + L))) =
      flow.projection (waistChart T (waistExp w)) := by
  let z : ℍ := ⟨waistExp w,hw⟩
  have he : waistExp (w + L) = (↑(Axial.diagonal L • z) : ℂ) := by
    rw [waist_exp_add,Axial.diagonal_smul,UpperHalfPlane.coe_pos_real_smul,Complex.real_smul]
  rw [he,waist_chart_at,hd,flow.deck_proj]
  exact congrArg _ (waist_chart_at T z).symm

theorem MarkedFlow.waist_log_chart (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hw : waistExp w ∈ flow.waistOpen S k T) (v : V) :
    flow.waistLogQ T v w = fibre_quadratic flow.valid.1 S k (c₀ v) (t T (waistExp w)) *
      deriv (t T ∘ waistExp) w ^ 2 := by
  have he := (flow.waist_coord_analytic S k hw).differentiableAt
  rw [waistLogQ,flow.waist_quadratic_chart S k hc ht hw,waistLocalQ,
    (he.hasDerivAt.comp w (waist_exp_deriv w)).deriv,mul_pow,mul_assoc]

theorem MarkedFlow.waist_log_periodic (hc : MarkedFlow.Control hr i flow)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hd : ∀ u : ℍ, diskRead T (Axial.diagonal L • u) = flow.deck d (diskRead T u))
    (v : V) (hw : 0 < (waistExp w).im) :
    flow.waistLogQ T v (w + L) = flow.waistLogQ T v w := by
  obtain ⟨j,hj⟩ := flow.waist_member flow.S T hw
  let u := flow.waistCoord flow.S j T
  have he : u ∘ waistExp ∘ (fun z => z + (L : ℂ)) =ᶠ[𝓝 w] u ∘ waistExp := by
    filter_upwards [(waist_exp_deriv w).continuousAt.eventually
      (Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hw))] with y hy
    simp only [Function.comp_apply,u,waistCoord,flow.waist_exp_project hd (w := y) hy]
  have hj' : waistExp (w + L) ∈ flow.waistOpen flow.S j T :=
    ⟨waist_exp_pos hw L,by rw [flow.waist_exp_project hd hw]; exact hj.2.1,
      show u (waistExp (w + L)) ∈ _ by
        rw [show u (waistExp (w + L)) = u (waistExp w) from he.self_of_nhds]
        exact hj.2.2⟩
  have ha := (flow.waist_coord_analytic flow.S j hj').differentiableAt
  have hp : DifferentiableAt ℂ (u ∘ waistExp) (w + L) :=
    ha.comp _ (waist_exp_deriv _).differentiableAt
  have hh := (hp.hasDerivAt.comp w ((hasDerivAt_id' w).add_const (L : ℂ))).deriv
  rw [mul_one,show (u ∘ waistExp) ∘ (fun z => z + (L : ℂ)) = u ∘ waistExp ∘
    (fun z => z + (L : ℂ)) from rfl,he.deriv_eq] at hh
  rw [flow.waist_log_chart flow.S j hc ht hj',flow.waist_log_chart flow.S j hc ht hj]
  change fibre_quadratic flow.valid.1 flow.S j (c₀ v) (u (waistExp (w + L))) *
    deriv (u ∘ waistExp) (w + L) ^ 2 = _
  rw [← hh,show u (waistExp (w + L)) = u (waistExp w) from he.self_of_nhds]

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
