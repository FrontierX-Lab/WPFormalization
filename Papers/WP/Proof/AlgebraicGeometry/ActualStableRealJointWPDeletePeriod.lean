import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowCuspLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickOldDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableDeck

/-! Peripheral monodromy in a smooth family under deletion of the first marked point. -/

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

namespace Deletion

open Sphere Function.Periodic Physical.Liouville
open scoped Real
local notation "p₀" => 2 * (π : ℂ) * Complex.I
local notation "SL₂" => SL(2, ℝ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
variable {C : StableMarkedCurveFamily G₀ g n} [Smooth C.prestable.projection]
local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => BorderedWP.MarkedRepresentation Pₙ 0
variable {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n hr) 0}
local notation "Δ" => linearGroup (markedImage ρ)
local notation "π₁" => OrbitSurface.projection Δ
local notation "Fₙ" => actualWPStableFN g n hr 0 (fun _ => le_rfl)


theorem end_lift (e : UniformizedBy hr C ρ)
    (D : Disk C.prestable.projection) (t : Fin n) (ht : D.point 0 = C.prestable.marks t) :
    ∃ (b : ℂ → ℍ) (R : ℝ), ∀ v : ℂ, v.re < R →
      ContinuousAt b v ∧
      (e.choose.symm (oldPoint (Δ) (π₁ (b v)))).point = D.point (Complex.exp v) ∧
      b (v + p₀) = ρ.val.hom ((Pₙ).generator t) • b v := by
  have h₀ := mem_ball_self (x := (0 : ℂ)) D.pos
  have he : (e.choose ∘ parametrization hr D) 0 = markedCentre ρ t := by
    rw [Function.comp_apply,← e.choose_spec]
    exact congrArg e.choose (Surface.ext ((param_point hr D h₀).trans ht))
  obtain ⟨Q,L,T,hq,hL,hp,hm⟩ := CuspLoop.marked_period ρ (Fₙ)
    (actualWPPeripheral_positive g n hr) t (uniformized_disk hr e.choose D h₀) he
  obtain ⟨A,R,K,_,ha⟩ := cusp_tail (hp.and
    (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds _ D.pos))) hq hL
  refine ⟨fun v => T • cuspHeight L A v,R,fun v hv => ?_⟩
  obtain ⟨⟨hs,hb⟩,hd,hi,he',_⟩ := ha v hv
  have hu := zero_lt_one.trans hi
  refine ⟨?_,?_,?_⟩
  · apply (isometry_smul ℍ T).continuous.continuousAt.comp
    apply UpperHalfPlane.isEmbedding_coe.continuousAt_iff.mpr
    apply hd.continuousAt.congr
    filter_upwards [(Complex.continuous_im.continuousAt.comp hd.continuousAt).eventually
      (lt_mem_nhds hu)] with w hw
    exact (congrArg (fun z : ℍ => (z : ℂ))
      (UpperHalfPlane.ofComplex_apply_of_im_pos hw)).symm
  · rw [← hs _ he',Function.comp_apply,e.choose.symm_apply_apply]
    exact param_point hr D hb
  dsimp only
  rw [cuspHeight_period L A hu,hm]

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
