import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManySize
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedModelGrowth

/-! A common central isometry and frame bound for the moving rational sphere. -/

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
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Many

variable {n : ℕ} {hₙ : 2 < 2 * 0 + n}
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Y" => Model (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)
variable {i : Index (families hₙ)}
local notation "Y₀" u:max => Pieces.curve (domains hₙ) i (c₀ u)

local notation "Rₙ" => actualWPReference 0 n hₙ
local notation "Pₙ" => actualWPPeripheral 0 n hₙ
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ 0 n
local notation "Iₙ" => Fin (n - 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension 0 n)}
    [Smooth ((domains hₙ).curve i (complexify (WP.dimension 0 n) x)).prestable.projection]
    (flow : MarkedFlow hₙ i x)
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville

open WP.V5.Spectral.FilledWeightCocycle
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise
local notation "Jₙ" => Hermitian.J (WP.dimension 0 n)

theorem MarkedFlow.base_matrix (h : MarkedFlow.Control hₙ i flow) :
    ∃ A : SL₂, ∀ z, flow.U x (flow.F.symm z) = A • z := by
  let S := flow.b.toSL2R
  let H := diskMove S 1 flow.F (flow.U x)
  have hh (z : ℂ) (hz : z ∈ 𝔻₀) : AnalyticAt ℂ H z := by
    obtain ⟨B⟩ := flow.rebase h z
    have hu : B.H x = H := by
      have hl : B.lift x = flow.U x := by
        ext w
        rw [Rebase.lift, Homeomorph.trans_apply, flow.vanishes, B.identity]
      rw [Rebase.H, hl]
    have ht : Tendsto (fun w => (x, w)) (𝓝 z) (𝓝 (x, z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    rw [← hu]
    exact DifferentiableOn.analyticAt
      (s := {w | DifferentiableAt ℂ (B.H x) w})
      (fun _ hw => DifferentiableAt.differentiableWithinAt hw)
      (ht.eventually ((B.H_regular h hz).mono fun _ hv => hv.2))
  let W := flow.F.symm.trans (flow.U x)
  have he : ⇑W = diskLift (1 : SL₂)⁻¹ ∘ H ∘ diskRead S⁻¹ := by
    funext z
    change _ = diskLift (1 : SL₂)⁻¹ (diskRead 1 (flow.U x
      (flow.F.symm (diskLift S (diskRead S⁻¹ z)))))
    have hd : diskLift S (diskRead S⁻¹ z) = z := by
      simpa only [inv_inv] using diskLift_read S⁻¹ z
    rw [diskLift_read, hd]
    rfl
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ W := by
    rw [he]
    intro z
    have hh₀ : ContDiffAt ℂ ∞ H (diskRead S⁻¹ z) := (hh _ (diskRead_mem _ _)).contDiffAt
    have hm : H (diskRead S⁻¹ z) ∈ 𝔻₀ := mem_ball_zero_iff.mpr (diskMove_mem _ _ _ _ _)
    exact (diskLift_smooth (1 : SL₂)⁻¹ hm).comp z
      (hh₀.contMDiffAt.comp z (diskRead_smooth S⁻¹ z))
  obtain ⟨h₁, h₂⟩ := removable_equivalence W ∅ finite_empty (fun z _ => hs z)
  exact Physical.Disc.half_plane_rigidity W h₁ h₂

theorem MarkedFlow.branch_centre (h : MarkedFlow.Control hₙ i flow) :
    ∃ A : SL₂, ∀ {r : Y × ℂ → ℍ} {z : ℂ}, flow.At r z →
      flow.branch r (c₀ x, flow.affineDisk z) = ↑(A • diskLift flow.b.toSL2R z) := by
  obtain ⟨A, ha⟩ := flow.base_matrix h
  refine ⟨A, fun {r z} hr => ?_⟩
  rw [branch, ContinuousLinearEquiv.symm_apply_apply, hr.2.1, ha]

open Drop Drop.Several
local notation "Jv" v:max => SmoothCurves.rotation (WP.dimension 0 n) v

theorem MarkedFlow.Z_model (h : MarkedFlow.Control hₙ i flow) (T : SL₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : V) (b : ℂ → ℂ) (z : ℂ) (τ : ℍ) (M : ℝ),
      AnalyticAt ℂ b z → b z ∈ 𝔻₀ → diskLift flow.b.toSL2R (b z) = T • τ → 1 ≤ τ.im →
      0 ≤ M → traceWedge (fderiv ℝ (flow.Z h v ∘ b) z)
        (fderiv ℝ (flow.Z h (Jv v) ∘ b) z) ≤ M ^ 2 →
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖fderiv ℝ (flow.Z h v ∘ b) z w‖ ≤
        C * (1 + ‖(τ : ℂ)‖) ^ 2 * M := by
  obtain ⟨A, hA⟩ := flow.branch_centre h
  obtain ⟨C, hc, hm⟩ := model_growth (A * T)
  refine ⟨C, hc, ?_⟩
  intro v b z τ M hb hz ht hτ hM hw w h₁
  obtain ⟨r, hr⟩ := flow.branches h hz
  let t := flow.affineDisk ∘ b
  let g := flow.branch r
  have hk : AnalyticAt ℂ t z := (flow.affine_regular hz).1.comp hb
  have hg : ∀ᶠ q in 𝓝 (c₀ x, t z), RegularMap g q := hr.self_of_nhds.2.2.mono fun _ hy => hy.1
  have he (s) : flow.Z h s ∘ b =ᶠ[𝓝 z] markedCurrent Jₙ g (c₀ x) (c₀ s) ∘ t :=
    (flow.Z_near h s hz hr).comp_tendsto hb.continuousAt.tendsto
  have hj : c₀ (Jv v) = Jₙ (c₀ v) := complex_rotation v
  rw [(he v).fderiv_eq, (he (Jv v)).fderiv_eq, hj] at hw
  have h₂ : ‖deformation Jₙ (poincareLog g) (c₀ v) (c₀ x, t z) (fderiv ℝ t z w)‖ ≤ M := by
    apply le_of_sq_le_sq _ hM
    refine (Drop.Several.regular_size hk hg _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
      (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁))
  obtain ⟨θ, hθ⟩ := marked_frame_derivative Jₙ hg (c₀ v)
  obtain ⟨_, hs⟩ := marked_current Jₙ hg
  have ha : g (c₀ x, t z) = (↑((A * T) • τ) : ℂ) := by
    rw [mul_smul, ← ht]
    exact hA hr.self_of_nhds
  rw [(he v).fderiv_eq, fderiv_comp z ((hs (c₀ v)).2.1.differentiableAt (by simp))
    (hk.differentiableAt.restrictScalars ℝ), ContinuousLinearMap.comp_apply, hθ, ha]
  exact (hm τ hτ θ _).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))


end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
