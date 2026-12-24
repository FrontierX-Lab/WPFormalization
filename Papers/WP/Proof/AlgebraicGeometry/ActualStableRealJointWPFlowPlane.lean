import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowProtect
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyControl

/-! The unramified disk projection of a based marked plane. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable (i : Index (families h))
local notation "Y₀" u:max => Pieces.curve (domains h) i (c₀ u)

local notation "Rₙ" => actualWPReference g n h
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory


variable (C : StableMarkedCurveFamily G₀ g n) [Smooth C.prestable.projection]
    (E : CompleteSurface (actualWPReference g n h).val ≃ₜ Surface h C)
    (F : ℍ ≃ₜ ℍ) (S : SL(2, ℝ))

def plane : ℂ → Surface h C := ((E ∘ π₀) ∘ F.symm) ∘ diskLift S

variable {E F} (hb : BasedPlane h C E F)

include hb in
theorem plane_smooth {z : ℂ} (hz : z ∈ 𝔻₀) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (plane h C E F S) z :=
  (hb.2 _).comp z (diskLift_smooth _ hz)

theorem plane_inj (E : Cₛ ≃ₜ Surface h C) (F : ℍ ≃ₜ ℍ) {z : ℂ} (hz : z ∈ 𝔻₀) :
    ∃ U ∈ 𝓝 z, InjOn (plane h C E F S) U := by
  have hh : IsLocalHomeomorph ((E ∘ π₀) ∘ F.symm) :=
    (E.isLocalHomeomorph.comp (projection_local _)).comp F.symm.isLocalHomeomorph
  obtain ⟨U,ho,hu,hi⟩ := hh.isLocallyInjective (diskLift S z)
  have h' := (diskLift_smooth S hz).continuousAt.eventually (ho.eventually_mem hu)
  refine ⟨_,inter_mem (isOpen_ball.mem_nhds hz) h',?_⟩
  intro a ha b hb' hab
  have hh' := hi ha.2 hb'.2 hab
  rw [← diskRead_lift S ha.1,← diskRead_lift S hb'.1,hh']

variable (D : Forget.Fibre.Disk C.prestable.projection)
include hb in
theorem plane_regular {z : ℂ} (hz : z ∈ 𝔻₀)
    (hh : plane h C E F S z ∈ (diskChart h C D).source) :
    let f := coordinate h (C := C) D ∘ plane h C E F S
    AnalyticAt ℂ f z ∧ deriv f z ≠ 0 := by
  let e := diskChart h C D
  let f := coordinate h (C := C) D ∘ plane h C E F S
  have he : e ∈ maximalAtlas 𝓘(ℂ) ∞ (Surface h C) := subset_maximalAtlas (in_atlas h C D)
  let U := 𝔻₀ ∩ (plane h C E F S) ⁻¹' e.source
  have hs : U ∈ 𝓝 z := inter_mem (isOpen_ball.mem_nhds hz)
    ((plane_smooth h C S hb hz).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hh))
  have hd : DifferentiableOn ℂ f U := by
    intro v hv
    have hm := (contMDiffAt_of_mem_maximalAtlas he hv.2).comp v (plane_smooth h C S hb hv.1)
    exact ((contMDiffAt_iff_contDiffAt.mp hm).differentiableAt (by simp)).differentiableWithinAt
  have ha := hd.analyticAt hs
  obtain ⟨V',hv,hi⟩ := plane_inj h C S E F hz
  exact ⟨ha,Uniformization.deriv_ne_zero_of_injOn ha (inter_mem hs hv)
    (fun _ h₁ _ h₂ hab => hi h₁.2 h₂.2 (e.injOn h₁.1.2 h₂.1.2 hab))⟩
end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
