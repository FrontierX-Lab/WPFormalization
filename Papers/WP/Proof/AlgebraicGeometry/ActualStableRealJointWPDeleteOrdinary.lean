import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeletePeriod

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


theorem filled_lift (e : UniformizedBy hr C ρ)
    (D : Disk C.prestable.projection) (ht : ∀ i, D.point 0 ≠ C.prestable.marks i) :
    ∃ (b : ℂ → ℍ) (R : ℝ), ∀ v : ℂ, v.re < R →
      ContinuousAt b v ∧
      (e.choose.symm (oldPoint (Δ) (π₁ (b v)))).point = D.point (Complex.exp v) ∧
      b (v + p₀) = b v := by
  have h₀ := mem_ball_self (x := (0 : ℂ)) D.pos
  let f := e.choose ∘ parametrization hr D
  have he : Ordinary (markedImage ρ) (f 0) := by
    apply (ordinary_iff ρ).mpr
    intro j h
    rw [← e.choose_spec] at h
    exact ht j ((param_point hr D h₀).symm.trans (congrArg Surface.point
      (e.choose.injective h)))
  obtain ⟨q,hq⟩ := he
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (Δ) q
  let p := oldPoint (Δ) ∘ π₁
  have hp : IsLocalHomeomorph p := (oldPoint_isOpenEmbedding (Δ)).isLocalHomeomorph.comp
    (OrbitSurface.projection_isCoveringMap (Δ)).isLocalHomeomorph
  let l := hp.localInverseAt z
  have hz : f 0 ∈ l.source := hq ▸ hp.apply_self_mem_localInverseAt_source
  have hm : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt f w ∧ f w ∈ l.source ∧ w ∈ ball 0 D.r := by
    have hc : ContinuousAt f 0 := (uniformized_disk hr e.choose D h₀).1.continuousAt
    filter_upwards [hc.eventually (l.open_source.mem_nhds hz),ball_mem_nhds _ D.pos]
      with w hw hw'
    exact ⟨(uniformized_disk hr e.choose D hw').1.continuousAt,hw,hw'⟩
  obtain ⟨R,hR⟩ := exp_tail (eventually_nhdsWithin_of_eventually_nhds hm)
  refine ⟨fun v => l (f (Complex.exp v)),R,fun v hv => ?_⟩
  obtain ⟨hc,hl,hb⟩ := hR v hv
  refine ⟨((l.continuousAt hl).comp hc).comp Complex.continuous_exp.continuousAt,?_,?_⟩
  · have hh : p (l (f (Complex.exp v))) = f (Complex.exp v) :=
      hp.apply_localInverseAt_of_mem hl
    change (e.choose.symm (p (l (f (Complex.exp v))))).point = _
    rw [hh]
    unfold f
    rw [Function.comp_apply,e.choose.symm_apply_apply]
    exact param_point hr D hb
  dsimp only
  rw [Complex.exp_periodic]

end Deletion
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
