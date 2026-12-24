import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalRemoval

/-! A marked disk with one additional ordinary point as its origin. -/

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

variable (E : CompleteSurface (Subtype.val (actualWPReference 0 (qₙ + 3) (stable_count qₙ)))
    ≃ₜ Surface (stable_count (qₙ + 1)) C) (F : ℍ ≃ₜ ℍ) (S : SL₂)

theorem univ_finite (hE : ∀ j : Fin (qₙ + 3), E (referenceCentre P₄ j) = marked h₅ j.succ) (w : ℍ) :
    loc h₅ C false (read h₅ C false (E (referenceProjection (R₄) w))) =
      E (referenceProjection (R₄) w) := by
  have hn : E (referenceProjection (R₄) w) ≠ loc h₅ C true 0 := by
    rw [loc_infty, show three h₅ 2 = (1 : Fin (qₙ + 3)).succ from rfl, ← hE]
    intro h
    exact Sum.inl_ne_inr (E.injective h)
  obtain ⟨z, hz⟩ := (loc_range h₅ C false _).mpr hn
  rw [hz, read_loc]

theorem univ_smooth (hE : ∀ j : Fin (qₙ + 3), E (referenceCentre P₄ j) = marked h₅ j.succ)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R₄) ∘ F.symm))
    {z : ℂ} (hz : z ∈ 𝔻₀) : ContDiffAt ℂ 1 (sheet h₅ C E F S) z := by
  have h := read_analytic h₅ C false (sheet h₅ C E F S z)
  unfold sheet at h
  rw [univ_finite C E hE] at h
  have ht := (hF _).comp z (diskLift_smooth S hz)
  exact (h.comp z ht).contDiffAt.of_le (by simp)

theorem univ_injective (hE : ∀ j : Fin (qₙ + 3), E (referenceCentre P₄ j) = marked h₅ j.succ)
    {z : ℂ} (hz : z ∈ 𝔻₀) :
    ∃ U ∈ 𝓝 z, InjOn (sheet h₅ C E F S) U := by
  obtain ⟨e, he, he'⟩ := (projection_local (R₄)) (F.symm (diskLift S z))
  have hh := F.symm.continuous.continuousAt.comp (diskLift_smooth S hz).continuousAt
  have h := hh.eventually (e.open_source.eventually_mem he)
  refine ⟨_, inter_mem (isOpen_ball.mem_nhds hz) h, ?_⟩
  intro a ha b hb hab
  have hk := congrArg (loc h₅ C false) hab
  unfold sheet at hk
  rw [univ_finite C E hE, univ_finite C E hE] at hk
  have hw := E.injective hk
  rw [he'] at hw
  have hu := F.symm.injective (e.injOn ha.2 hb.2 hw)
  rw [← diskRead_lift S ha.1, ← diskRead_lift S hb.1, hu]

theorem univ_regular (hE : ∀ j : Fin (qₙ + 3), E (referenceCentre P₄ j) = marked h₅ j.succ)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R₄) ∘ F.symm))
    (z : ℂ) (hz : z ∈ 𝔻₀) :
    AnalyticAt ℂ (sheet h₅ C E F S) z ∧ deriv (sheet h₅ C E F S) z ≠ 0 := by
  have hd : DifferentiableOn ℂ (sheet h₅ C E F S) 𝔻₀ := fun _ hw =>
    ((univ_smooth C E F S hE hF hw).differentiableAt one_ne_zero).differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_ball z hz
  obtain ⟨U, hu, hi⟩ := univ_injective C E F S hE hz
  exact ⟨ha, Uniformization.deriv_ne_zero_of_injOn ha hu hi⟩


end Sphere.Universal

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
