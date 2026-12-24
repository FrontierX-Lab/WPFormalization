import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMovingMany
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiPatchDensity

/-! Smooth central density for finitely many moving points and one ordinary point. -/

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

open WP.Geometry.Cohomology Physical Pieces
open WP.Geometry.Prestable
namespace Sphere.Universal

variable {qₙ : ℕ}

local notation "h₄" => (stable_count qₙ)
local notation "h₅" => (stable_count (qₙ + 1))
local notation "V₅" => Model (WP.dimension 0 (qₙ + 4))
local notation "C₅" => StableMarkedCurveFamily G₀ 0 (qₙ + 4)
variable (C : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth C.prestable.projection]
local notation "R₀" x:max => retainedCurve h₄ x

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
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
local notation "R₄" => actualWPReference 0 (qₙ + 3) h₄
local notation "P₄" => actualWPPeripheral 0 (qₙ + 3) h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
local notation "M₅" x:max => Surface h₅ x
local notation "Ref" => CompleteSurface (Subtype.val (R₄))
local notation "SL₂" => SL(2, ℝ)

local notation "Γ" r:max => linearGroup (markedImage r)
local notation "Pr" r:max => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ r)
local notation "Target" r:max => CompleteSurface (markedImage r)
local notation "Y₄" x:max => Surface h₄ (R₀ x)

def DiskReading (D : StableMarkedCurveFamily G₀ 0 (qₙ + 4)) [Smooth D.prestable.projection] (G Q
  : ℂ → ℂ) : Prop :=
  ∃ (T : SL₂) (r : Raw) (K : Y₄ D ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Target r),
    (∀ j, K (marked h₄ j) = markedCentre r j) ∧
    ∀ᶠ z in 𝓝 0, K (forgetPoint D (loc h₅ D false (G z))) =
      oldPoint (Γ r) ((Pr r) (diskLift T (Q z)))

open SmoothCurves
variable (i : Index (families (stable_count (qₙ + 1))))
local notation "Y" u:max => Pieces.curve (domains h₅) i u

theorem disk_family {x : V₅} (hx : x ∈ valid h₅ i) :
    ∃ (G : ℂ → ℂ) (H : V₅ → ℂ → ℂ), AnalyticAt ℂ G 0 ∧ deriv G 0 ≠ 0 ∧ G 0 = 0 ∧
      ContDiffAt ℝ ∞ (fun y => ‖deriv (H y) 0‖ ^ 2) x ∧
      ∀ᶠ y in 𝓝 x, H y 0 = 0 ∧ AnalyticAt ℂ (H y) 0 ∧ deriv (H y) 0 ≠ 0 ∧
        ∃ _ : Smooth (Y y).prestable.projection, DiskReading (Y y) G (H y) := by
  let _ := marked_smooth_fibre h₅ i hx
  obtain ⟨Φ, τ, hφ, hc, ht, hx₀, hz, hs, hj⟩ := moving_many h₅ i (by omega) x hx
  obtain ⟨E, he⟩ := based_exists (Y x)
  obtain ⟨F, b, hf, hb⟩ := based_origin (Y x) E he
  let G := sheet h₅ (Y x) E F b.toSL2R
  have hg := univ_regular (Y x) E F b.toSL2R he.1 hf
  obtain ⟨hg₀, hn⟩ := hg 0 (mem_ball_self one_pos)
  let P := fun (y : V₅) (Q : ℂ → ℂ) =>
    LiftData G (finitePatches Φ (fun j => τ j y)) 1 Q ∧
      ∃ _ : Smooth (Y y).prestable.projection, DiskReading (Y y) G Q
  let H := fun y => Classical.epsilon (P y)
  have hh : ∀ᶠ y in 𝓝 x, P y (H y) := by
    filter_upwards [hj] with y hy
    obtain ⟨hS, J, hJ, hJ'⟩ := hy
    obtain ⟨Q, T, r, K, hQ, hK, hr⟩ := projected_motion (Y x) E F b (Y y) J he _ hJ hJ'
    apply Classical.epsilon_spec
    refine ⟨Q, hQ, hS, T, r, K, hK, ?_⟩
    have ho := hg₀.continuousAt.tendsto
    rw [hb] at ho
    filter_upwards [ho.eventually (finite_off hz (fun j => τ j y))] with z h
    specialize hr z
    rw [h, Pi.zero_apply, add_zero] at hr
    exact hr
  obtain ⟨hH, hk⟩ := finite_density (H := H) hg hφ hc (by rw [hb]; exact hz) ht hx₀ hs (hh.mono
    fun _ hy => hy.1)
  refine ⟨G, H, hg₀, hn, hb, hH, ?_⟩
  filter_upwards [hk, hh] with y hy hy' using ⟨hy.1, hy.2.1, hy.2.2, hy'.2⟩

end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
